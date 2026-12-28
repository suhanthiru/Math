# When input coordinates change neural collapse

[Read the research draft](orientation.pdf) · [Download the verification package](orientation-verification.zip) · [Check the archive hash](orientation-verification.sha256)

Rotate the inputs and the incoming weights together. The network starts with exactly the same predictions in each coordinate system. In this six-example construction, all four AdamW runs first become permanently correct at update 48. Their limiting features still differ.

| Input coordinates | Class means form a regular simplex | Centered readout aligns with class means |
|---|---|---|
| Original | Yes | Yes |
| Cyclic planes | Yes | No |
| One plane | No | No |
| Two tuned planes | No | Yes |

The network has eight hidden ReLU units. Both full-batch gradient descent controls, with and without momentum, satisfy both equalities in every orientation. Within-class features remain separated in every run. The construction applies to a small neighborhood of selected initial weights. It does not measure how frequently the four outcomes occur in other networks.

## Reproduction

Extract the package and enter the coordinates directory. With Python 3.12, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0, run the following commands with assertions enabled.

~~~text
python -B coordinates_hashes.py
python -B verify_coordinates.py
~~~

The coordination replay verified 168 archived files and regenerated 22 proof tables byte for byte. The archive includes the manuscript source, individual checks and a reading guide. External review is pending.
