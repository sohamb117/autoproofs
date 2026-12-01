// Local summands of a seven-dimensional trilinear form. Included by hollow_codes.cpp.
struct Block {
    unsigned size;
    Row coefficients;
    Row functionals[3][8][8]{};

    Block(unsigned n, Row packed) : size(n), coefficients(packed) {
        unsigned limit=1U<<n;
        for (int h=0;h<3;++h) for (Row x=0;x<limit;++x) for (Row y=0;y<limit;++y)
            for (unsigned i=0;i<n;++i) for (unsigned j=0;j<n;++j) for (unsigned k=0;k<n;++k) {
                std::array<unsigned,3> index{};
                index[h]=i; index[(h+1)%3]=j; index[(h+2)%3]=k;
                unsigned bit=n*n*index[0]+n*index[1]+index[2];
                if ((packed>>bit&1) && (x>>i&1) && (y>>j&1)) functionals[h][x][y] ^= 1U<<k;
            }
    }
    Row value(Row x,Row y,Row z) const { return parity(functionals[0][x][y]&z); }
};

std::vector<Block> blocks;
Row pair_functionals[3][128][128];
unsigned contraction_ranks[3][128];
unsigned weight(int h,Row x) { return contraction_ranks[h][x]; }
Row mul(int h,Row x,Row y) { return pair_functionals[h][x][y]; }
bool eligible(Row x) { return weight(0,x)>=5 || weight(1,x)>=5 || weight(2,x)>=5; }

bool set_model(const std::string &name) {
    unsigned dimensions=0;
    for (char c : name) {
        switch (c) {
            case '1': blocks.emplace_back(1,1); break;
            case 'D': blocks.emplace_back(2,22); break;
            case 'A': blocks.emplace_back(3,263252); break;
            case 'C': blocks.emplace_back(3,266324); break;  // cyclic rotation of A
            case 'B': blocks.emplace_back(3,268386); break;
            default: return false;
        }
        dimensions += blocks.back().size;
    }
    if (dimensions!=7) return false;
    for (int h=0;h<3;++h) for (Row x=0;x<128;++x) {
        for (Row y=0;y<128;++y) {
            unsigned offset=0;
            for (const auto &block : blocks) {
                Row mask=(1U<<block.size)-1;
                pair_functionals[h][x][y] |= block.functionals[h][(x>>offset)&mask][(y>>offset)&mask]<<offset;
                offset += block.size;
            }
        }
        std::vector<Row> rows;
        for (int i=0;i<7;++i) rows.push_back(mul(h,x,1U<<i));
        contraction_ranks[h][x]=rank(rows);
    }
    return true;
}

// Enumerate first-axis changes that can be undone by basis changes on axes two
// and three. Each pair of changes on the last two axes transforms the slice span.
using Action = std::array<Row,128>;
std::vector<Action> first_actions() {
    std::vector<Action> result;
    unsigned offset=0;
    for (unsigned id=0;id<blocks.size();++id) {
        const auto &block=blocks[id];
        unsigned n=block.size, limit=1U<<n;
        std::vector<Basis> gl;
        for (Row encoded=0;encoded<(1U<<(n*n));++encoded) {
            Basis g{};
            std::vector<Row> columns;
            for (unsigned i=0;i<n;++i) { g[i]=(encoded>>(i*n))&(limit-1); columns.push_back(g[i]); }
            if (rank(columns)==n) gl.push_back(g);
        }
        std::map<Row,Row> decode_slice;
        for (Row x=0;x<limit;++x) {
            Row matrix=0;
            for (unsigned j=0;j<n;++j) for (unsigned k=0;k<n;++k)
                matrix |= block.value(x,1U<<j,1U<<k)<<(n*j+k);
            decode_slice[matrix]=x;
        }
        assert(decode_slice.size()==limit);
        std::set<Basis> lifts;
        for (const auto &b : gl) for (const auto &c : gl) {
            Basis images{};
            bool valid=true;
            for (unsigned i=0;i<n;++i) {
                Row matrix=0;
                for (unsigned j=0;j<n;++j) for (unsigned k=0;k<n;++k)
                    matrix |= block.value(1U<<i,b[j],c[k])<<(n*j+k);
                if (!decode_slice.contains(matrix)) { valid=false; break; }
                images[i]=decode_slice.at(matrix);
            }
            if (valid) lifts.insert(images);
        }
        for (const auto &g : lifts) {
            Action action{};
            Row local_mask=(limit-1)<<offset;
            for (Row x=0;x<128;++x) action[x]=(x&~local_mask) | (combination(g,(x&local_mask)>>offset)<<offset);
            result.push_back(action);
        }
        unsigned next=offset+n;
        for (unsigned j=id+1;j<blocks.size();++j) {
            if (blocks[j].size==n && blocks[j].coefficients==block.coefficients) {
                Action swap{};
                for (Row x=0;x<128;++x) {
                    Row difference=((x>>offset)^(x>>next))&(limit-1);
                    swap[x]=x^(difference<<offset)^(difference<<next);
                }
                result.push_back(swap);
            }
            next += blocks[j].size;
        }
        offset += n;
    }
    return result;
}
