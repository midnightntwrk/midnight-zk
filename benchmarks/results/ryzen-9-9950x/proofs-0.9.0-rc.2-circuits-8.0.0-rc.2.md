# Prover benchmarks

- Commit: `1a68fcb73f4c`
- CPU: AMD Ryzen 9 9950X 16-Core Processor
- Logical cores: 32
- OS: linux x86_64
- Date: 2026-11-27

## 32 threads

| workload     | pcs       |   k |    median |       min | ±MAD% |  verify | proof bytes |
| ------------ | --------- | --: | --------: | --------: | ----: | ------: | ----------: |
| zswap_output | kzg       |  13 |  98.30 ms |  95.05 ms |   0.8 | 1.94 ms |        4516 |
| zswap_output | fflonk-t8 |  13 | 134.66 ms | 131.72 ms |   1.8 | 1.61 ms |        3908 |
| poseidon     | kzg       |  14 | 152.69 ms | 152.40 ms |   0.2 | 1.67 ms |        2964 |
| poseidon     | fflonk-t8 |  14 | 218.04 ms | 215.95 ms |   0.7 | 1.27 ms |        2452 |
| sha_preimage | kzg       |  13 |  65.93 ms |  64.05 ms |   2.8 | 1.80 ms |        4020 |
| sha_preimage | fflonk-t8 |  13 |  99.50 ms |  97.98 ms |   0.4 | 1.44 ms |        3476 |
| ecdsa        | kzg       |  15 | 649.18 ms | 646.71 ms |   0.4 | 2.88 ms |        6132 |
| ecdsa        | fflonk-t8 |  15 | 773.03 ms | 767.73 ms |   0.7 | 1.83 ms |        5236 |
| schnorr      | kzg       |  10 |  24.32 ms |  23.90 ms |   1.7 | 1.66 ms |        3348 |
| schnorr      | fflonk-t8 |  10 |  30.68 ms |  30.37 ms |   0.3 | 1.23 ms |        2708 |
| jwt          | kzg       |  17 |   1.802 s |   1.781 s |   1.0 | 3.44 ms |        7044 |
| aggregation  | kzg       |  16 |   1.052 s |   1.046 s |   0.5 | 2.85 ms |        5508 |
| aggregation  | fflonk-t8 |  16 |   1.296 s |   1.283 s |   0.4 | 1.91 ms |        4532 |
| ivc_step     | fflonk-t8 |  15 | 839.29 ms | 833.86 ms |   0.6 | 4.27 ms |        4820 |
