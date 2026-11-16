contract Bet {

    bool player_has_joined;
    address owner;
    address oracle;
    address player;
    int rate;
    bool player_won;

    constructor(address oracle_addr, int initial_rate) payable {
        require(oracle_addr != address(this));
        require(oracle_addr != address(0));
        owner = msg.sender;
        oracle = oracle_addr; 
        rate = initial_rate;
        player_has_joined = false;
        player_won = false;
    }

    function join() public payable {
        require (address(this).balance == 2 * msg.value && !player_has_joined) ;
        player = msg.sender ;
        player_has_joined = true; 
    }
    function win() public {
        require(player_won);
        player.transfer(address(this).balance); 
    }
    function set() public {
        require (msg.sender == oracle) ;
        player_won = true;
    }
}
