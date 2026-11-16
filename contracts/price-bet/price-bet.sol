contract Bet {

    bool player_has_joined;
    address owner;
    address oracle;
    address player;
    int rate;

    constructor(address oracle_addr, int initial_rate) payable {
        require(oracle_addr != address(this));
        require(oracle_addr != address(0));
        owner = msg.sender;
        oracle = oracle_addr; 
        rate = initial_rate;
        player_has_joined = false;
    }

    function join() public payable {
        require (address(this).balance == 2 * msg.value && !player_has_joined) ;
        player = msg.sender ;
        player_has_joined = true; 
    }
    function win() public {
        require(rate >100);
        require(player_has_joined);
        player.transfer(address(this).balance); 
    }

    function set(int x) public {
        require (msg.sender == oracle) ;
        rate = x; 
    }
}
