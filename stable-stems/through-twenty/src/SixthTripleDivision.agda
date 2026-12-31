{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthTripleDivision where

-- The C₉ summand makes order-three classes divisible by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import TenthCharts using (five-six)
open import TenthComplete using (module Lower)
import NinthTorsion as N
private
  module In = N.Nine
  E = GroupEquiv→GroupHom five-six
  R = GroupEquiv→GroupHom (invGroupEquiv five-six)

abstract
  fifth : (x : fst (A 5)) → Period 3 (A 5) x →
    T.∥ Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ x ∥₁
  fifth x p = T.map (λ { (v , t) →
    let a = Chart.divide 8 N.B (Lower.At.chart v t) 2 3 refl b killed in
    fst (fst a) , sym (homPresℤ· N.forget (fst a) (pos 3)) ∙ cong fst (snd a) }) Lower.exists
    where
    b : fst N.B
    b = x , multiply (A 5) x 3 3 ∙ cong (pos 3 ℤ[ A 5 ]·_) p ∙ rUnitℤ· (A 5) (pos 3)
    killed : Period 3 N.B b
    killed = kerGroup≡ In.scale (homPresℤ· N.forget b (pos 3) ∙ p)

  sixth : (x : fst (A 6)) → Period 3 (A 6) x →
    T.∥ Σ[ v ∈ fst (A 6) ] pos 3 ℤ[ A 6 ]· v ≡ x ∥₁
  sixth x p = T.map (λ { (v , t) → fst E v ,
      sym (homPresℤ· E v (pos 3)) ∙ cong (fst E) t ∙ secEq (fst five-six) x })
    (fifth (fst R x) (send {n = 3} R x p))
