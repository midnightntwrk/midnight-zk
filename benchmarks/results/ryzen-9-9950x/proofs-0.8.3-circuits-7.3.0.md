# Prover benchmarks

- Commit: `2fb4db55797a`
- CPU: AMD Ryzen 9 9950X 16-Core Processor
- Logical cores: 32
- OS: linux x86_64
- Date: 2026-11-30

## 32 threads

| workload     | pcs |   k |    median |       min | ±MAD% |  verify | proof bytes |
| ------------ | --- | --: | --------: | --------: | ----: | ------: | ----------: |
| zswap_output | kzg |  13 | 245.87 ms | 242.58 ms |   1.3 | 2.06 ms |        4832 |
| poseidon     | kzg |  14 | 269.52 ms | 267.02 ms |   0.6 | 1.53 ms |        2912 |
| sha_preimage | kzg |  13 | 156.10 ms | 149.18 ms |   3.3 | 2.02 ms |        4336 |
| ecdsa        | kzg |  15 |   1.787 s |   1.779 s |   0.3 | 3.33 ms |        9072 |
| schnorr      | kzg |  11 | 101.17 ms | 100.44 ms |   0.7 | 1.58 ms |        3296 |
| jwt          | kzg |  17 |   5.068 s |   5.058 s |   0.0 | 2.97 ms |        8032 |
| aggregation  | kzg |  19 |  21.669 s |  21.636 s |   0.1 | 2.76 ms |        6432 |
| ivc_step     | kzg |  19 |  20.892 s |  20.831 s |   0.1 | 9.93 ms |        6432 |
