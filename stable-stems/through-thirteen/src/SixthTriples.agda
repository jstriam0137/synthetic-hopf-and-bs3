{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthTriples where

-- The order-three subgroup on S⁶ is divisible by three.
-- Its composites with the third stem are killed by eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import TenthCharts using (five-six)
open import ThreeByThree using (send; Period)
open import TenthSuspensions using (A)
open import TenthDescent using (E₅)
import StemSeven.EtaPre as Pre
import BetaFive as Five
import TenthComplete as Ten
import NinthTorsion as N
open ST using (∣_∣₂)
open IsGroupHom


G = π'Gr 18 (S₊∙ 6)
private
  module X = GroupStr (snd (A 5))
  module Y = GroupStr (snd (A 6))
  f = GroupEquiv→GroupHom five-six
  g = GroupEquiv→GroupHom (invGroupEquiv five-six)
  s = fst (Stem.step 3 10)

  abstract
    divides : (c : Five.Candidate) (x : fst (A 5)) → pos 3 ℤ[ A 5 ]· x ≡ X.1g →
      Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ x
    divides (v , m) x z = fst (fst r) , sym (homPresℤ· N.forget (fst r) (pos 3)) ∙ cong fst (snd r)
      where
      module C = Chart 8 N.B (Ten.Lower.At.chart v m)
      u : fst N.B
      u = x , multiply (A 5) x 3 3 ∙ cong (pos 3 ℤ[ A 5 ]·_) z ∙ rUnitℤ· (A 5) (pos 3)
      r : Σ[ t ∈ fst N.B ] pos 3 ℤ[ N.B ]· t ≡ u
      r = C.divide 2 3 refl u (kerGroup≡ N.Nine.scale (homPresℤ· N.forget u (pos 3) ∙ z))


    lift-six : (c : Five.Candidate) (x : fst (A 6)) → Period 3 (A 6) x →
      Σ[ v ∈ fst (A 6) ] pos 3 ℤ[ A 6 ]· v ≡ x
    lift-six c x p = let v , q = divides c (fst g x) (send {n = 3} g x p)
      in fst f v , sym (homPresℤ· f v (pos 3)) ∙ cong (fst f) q ∙ secEq (fst five-six) x

  module At (u : S₊∙ 18 →∙ S₊∙ 15) where
    pre = Pre.With.At.by u (S₊∙ 6)
    abstract
      twenty-four : (v : fst (A 6)) → Period 24 G (fst pre v)
      twenty-four = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        send {n = 24} (π'∘∙Hom 18 v) (fst s ∣ u ∣₂) (Chart.period 23 _ (third-stem 11) _)

      eight : (x : fst (A 6)) → Period 3 (A 6) x → Period 8 G (fst pre x)
      eight x p = T.rec (ST.squash₂ _ _) (λ c → let v , q = lift-six c x p in
        cong (pos 8 ℤ[ G ]·_) (cong (fst pre) (sym q) ∙ homPresℤ· pre v (pos 3))
        ∙ sym (multiply G (fst pre v) 8 3) ∙ twenty-four v) Five.exists

abstract
  composite : (w : S₊∙ 16 →∙ S₊∙ 6) → Period 3 (A 6) ∣ w ∣₂ →
    (x : fst (Stem.G 3 11)) → Period 8 G (fst (π'∘∙Hom 18 w) x)
  composite w p x = subst (λ v → Period 8 G (fst (π'∘∙Hom 18 w) v)) (secEq s x)
    (test (invEq s x))
    where
    test : (u : fst (Stem.G 3 10)) → Period 8 G (fst (π'∘∙Hom 18 w) (fst s u))
    test = ST.elim (λ _ → ST.isSetPathImplicit) λ u → At.eight u ∣ w ∣₂ p
