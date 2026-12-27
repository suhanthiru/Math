# Data attribution

E. Alpaydin and C. Kaynak (1998), [Optical Recognition of Handwritten Digits](https://doi.org/10.24432/C50P49), UCI Machine Learning Repository. Released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [UCI dataset page](https://archive.ics.uci.edu/dataset/80/optical%2Brecognition%2Bof%2Bhandwritten%2Bdigits).

The bundled optdigits.tra is the unmodified 3,823-row training file from the [public archive](https://archive.ics.uci.edu/static/public/80/optical%2Brecognition%2Bof%2Bhandwritten%2Bdigits.zip), SHA-256 e1b683cc211604fe8fd8c4417e6a69f31380e0c61d4af22e93cc21e9257ffedd. No test data are used. The training code selects four distinct digits uniformly per seed, samples 16 rows per selected digit without replacement, relabels by selection order, divides counts by 16 and subtracts the mean of the 64 sampled rows columnwise. logs/digits/samples.csv gives the labels and zero-based row indices.
