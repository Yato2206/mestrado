/*
   Software Reliability Course
   Masters Course on CSE
   Ciencias.ULisboa
   Fall 2026

   Assignment 3, Problem 1

   Instructor: Antonia Lopes
   Student: Ricardo Pinto
   
  This model addresses an algorithm for the mutual exclusion problem.
  TO COMPLETE
  */


#define SIMPLE 1  /* Set SIMPLE to 1 for the simple model                  */
			            /* Set SIMPLE to 0 for the model considering shutdown.   */

#define  N  3 // number of processes      
    
//other required definitions

#if SIMPLE

//////////////////////////////	
// Simple Model of the Algorithm
//////////////////////////////	


//global vars 

//ghost vars 

active [N] proctype P (TOCOMPLETE)
{  
 TOCOMPLETE
}


//////////////////////////////	
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////		


#else 


//////////////////////////////	
// Model of the algorithm considering shutdown behaviour
//////////////////////////////	

//global vars 
TOCOMPLETE

//ghost vars 
TOCOMPLETE
active proctype P (TOCOMPLETE)
{  
 TOCOMPLETE
}



//////////////////////////////	
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////	



#endif