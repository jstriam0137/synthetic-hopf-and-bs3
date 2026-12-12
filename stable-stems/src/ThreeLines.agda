{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeLines where

-- The integral degree of a map on the suspended join of three
-- tautological circles over CP⁴ must be a multiple of three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (abs; pos; ℤ)
open import Cubical.Data.Nat using (discreteℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; yes; no; Dec)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import ThomSixDegree using (module A)
import ThomSixCube as Read
import TensorSeven as T
import TensorNine as N
import ThirdPairing as P
import ThirdNine as Nine
import PairingPinch as Pinch
import PairingRestriction as Restrict

private
  module M = Pinch.Multiple 9

  abstract
    nine : (r : typ P.Target → coHomK 6) (F : P.Family) →
      PT.∥ Σ[ v ∈ fst N.H ] ST.∣ r ∘ F ∘ T.axes ∣₂ ≡ pos 9 ℤ[ N.H ]· v ∥₁
    nine r F = PT.map witness (M.through F (fst (Nine.divisible F)) (snd (Nine.divisible F)))
      where
      witness : Restrict.At.Factor F (fst M.d) →
        Σ[ v ∈ fst N.H ] ST.∣ r ∘ F ∘ T.axes ∣₂ ≡ pos 9 ℤ[ N.H ]· v
      witness (v , h) = ST.∣ r ∘ v ∣₂ ,
        cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong r (h x y z) })
          ∙ N.divisible (fst M.d) (M.action T.c₂) ST.∣ r ∘ v ∣₂

    test : (r : typ P.Target → coHomK 6) (g : T.CP.HP 7 → typ P.Target)
      (m : ℤ) → ST.∣ r ∘ g ∣₂ ≡ m ℤ[ coHomGr 6 (T.CP.HP 7) ]· T.cube₇ → ¬ (abs m mod 3 ≡ 0) → ⊥
    test r g m e unit = PT.rec isProp⊥ (λ k → PT.rec isProp⊥
      (λ { (v , p) → N.obstruct m unit v (sym (pulled k) ∙ p) }) (nine r (g ∘ fst k))) T.lift-exists
      where
      pulled : (k : T.Lift) → ST.∣ r ∘ g ∘ fst k ∘ T.axes ∣₂ ≡ m ℤ[ N.H ]· (pos 6 ℤ[ N.H ]· T.triple)
      pulled k = cong (coHomFun 6 (fst k ∘ T.axes)) e
        ∙ homPresℤ· (coHomMorph 6 (fst k ∘ T.axes)) T.cube₇ m
        ∙ cong (m ℤ[ N.H ]·_) (T.cube-restriction k)

Family = A.Family P.Target
module On (r : typ P.Target → coHomK 6) (f : Family) where
  open Read.Read r f public
  abstract
    obstruction : abs fibre-degree mod 3 ≡ 0
    obstruction = check (discreteℕ (abs index mod 3) 0)
      where
      check : Dec (abs index mod 3 ≡ 0) → abs fibre-degree mod 3 ≡ 0
      check (yes p) = cong (_mod 3) (sym size) ∙ p
      check (no q) = Empty.rec (test r extend index cube-law q)
