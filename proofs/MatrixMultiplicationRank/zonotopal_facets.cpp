// Reuse the exact primitive-vector elimination and corpus parser from
// replays/fixed-factor-lists.tar.gz. Compile with assertions and -ftrapv.
#define ARRANGE_LIBRARY
#include "arrange.cpp"

struct Expected {
    int source, axis, deleted;
    int independent, facets, tight;
};

const vector<Expected> cases = {
    {73, 1, 5, 195506, 6244, 2},  {73, 1, 21, 193553, 6464, 1},
    {73, 1, 22, 193553, 6464, 1}, {85, 2, 19, 186534, 5267, 4},
    {85, 2, 20, 186534, 5267, 4}, {85, 2, 22, 187347, 5313, 6},
    {86, 2, 0, 181884, 3845, 2}
};

struct Arrangement {
    array<V, 22> forms;
    set<V> normals;
    int independent = 0;

    void enumerate(const R9& span, int start) {
        if (span.rank == 8) {
            ++independent;
            auto kernel = span.kernel();
            assert(kernel.size() == 1);
            normals.insert(kernel.front());
            return;
        }
        for (int i = start; i <= 22 - (8 - span.rank); ++i) {
            R9 next = span;
            next.add(forms[i], i);
            if (next.rank > span.rank) enumerate(next, i + 1);
        }
    }

    void check(const Expected& expected) {
        R9 full;
        for (int i = 0; i < 22; ++i) full.add(forms[i], i);
        assert(full.rank == 9);
        enumerate(R9{}, 0);

        array<int, 4> minimum{23, 23, 23, 23};
        int tight = 0;
        for (const auto& h : normals) {
            int active = 0;
            R9 zeros;
            for (int i = 0; i < 22; ++i) {
                I eval = 0;
                for (int j = 0; j < 9; ++j) eval += forms[i][j] * h[j];
                if (eval) ++active;
                else zeros.add(forms[i], i);
            }
            assert(zeros.rank == 8);
            int rank = Func(h).rank;
            assert(rank >= 1 && rank <= 3 && active >= 3 * rank);
            minimum[rank] = min(minimum[rank], active);
            tight += active == 3 * rank;
        }
        assert(minimum[1] == 4 && minimum[2] == 7 && minimum[3] == 9);
        assert(independent == expected.independent);
        assert(normals.size() == size_t(expected.facets) && tight == expected.tight);
        cout << expected.source << ' ' << expected.axis << ' ' << expected.deleted
             << " independent " << independent << " facets " << normals.size()
             << " minima " << minimum[1] << ' ' << minimum[2] << ' ' << minimum[3]
             << " tight " << tight << endl;
    }
};

int main(int argc, char** argv) {
    assert(argc == 2);
    ifstream corpus(argv[1]);
    array<T, 23> formula;
    size_t done = 0;
    for (int i = 0; done < cases.size() && readscheme(corpus, formula); ++i) {
        for (const auto& test : cases) {
            if (test.source != i) continue;
            Arrangement arrangement;
            int j = 0;
            for (int t = 0; t < 23; ++t)
                if (t != test.deleted) arrangement.forms[j++] = formula[t][test.axis];
            arrangement.check(test);
            ++done;
        }
    }
    assert(done == cases.size());
}
