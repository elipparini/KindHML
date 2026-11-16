// Adapted from: https://github.com/fsainas/contracts-verification-benchmark/tree/main/contracts/bank

contract Bank {
    mapping (address => int) funds;

    constructor() {}

    function deposit() public payable {
        require(msg.value > 0);
        funds[msg.sender] = funds[msg.sender] + msg.value;
    }


    function withdraw(int amount) public {
        require(amount > 0);
        require(amount <= funds[msg.sender]);

        funds[msg.sender] = funds[msg.sender] - amount;
        msg.sender.transfer(amount);
    }
}
