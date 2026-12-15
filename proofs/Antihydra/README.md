# Antihydra research checkpoint

**Open.** The seed-8 counter has been checked through step **4,026,509,724**. The work here supplies neither a proof for all time nor a bound on the last possible failure.

The initial state is \((a_0,b_0)=(8,0)\). Write \(y_i=a_i-1\), \(u_i=y_i\bmod 2\), and \(K_n=\sum_{i<n} u_i\). The update is \(2y_{i+1}=3y_i+u_i\) and \(b_n=3K_n-n\). At a first failure \(F\), all earlier counters are nonnegative and \(F=3K_F+1\).

## Finite computation

The [recorded run](computation/signed_carry_D30.txt) checked every prefix through \(p=2,684,354,560\), with \(K_p=1,342,169,908\). For \(p\le n\le 3K_p\), monotonicity gives \(b_n\ge 3K_p-n\ge 0\). This extends the verified range to the stated endpoint. The output also records the bit length and a residue of the final height.

From this directory, use a 64-bit Linux system with a C++17 compiler and GMP including its C++ bindings. Leave assertions enabled. The small run checks the three halting controls and a short seed-8 prefix.

```sh
g++ -O3 -std=c++17 computation/signed_carry.cpp -lgmpxx -lgmp -o /tmp/antihydra-check
/tmp/antihydra-check 16
```

Use argument `30` to reproduce the large run. It needs several GB of memory. The [block arithmetic](computation/residue_energy.cpp) checks the telescoping identity against the generated digits. The controls start at 6, 10 and 30 and first fail at 4, 7 and 10.

## Research notes and checks

The notes and accompanying `check_*.py` files in this folder cover intermediate results. Some checks use SymPy. The [analysis directory](analysis/) contains later exploratory calculations, including the [height minimum](analysis/height_minimum.py), [Dedekind sums](analysis/dedekind_transport.py), [character trace](analysis/character_trace.py) and [Fourier calculation](analysis/dilation_resolvent.py). The latter uses the real height interval inside \([7,8]\) to select the seed. It tests constants and individual modes. The uniform estimate needed to exclude first failure remains unproved.

To run representative checks with Python 3 and mpmath installed, use

```sh
python3 analysis/height_minimum.py
python3 analysis/dilation_resolvent.py
```

The [retired approaches](dead_ends.md) record counterexamples. References there to `work/` identify local scratch experiments outside this checkpoint.
