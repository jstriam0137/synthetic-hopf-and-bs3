{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCirclePairs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import ThreeByThree using (send; Period)
open IsGroupHom

-- Exponents for π₃₀ of the fourteenfold suspended Moore quotients.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.TorsionTransfer using (inverse; Inverse)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableStems.Range using (module Stem)
open import CellObstruction using (Degree)
open import EnhancedDegrees using (suspend-degree)
import EnhancedDegrees as D
import EighthClassification as BasisEight
import NineClassification as N
import TwelfthStable
import ThirteenComplete
import FourteenMooreExponent as M
import MooreIncidence

Incidence : (n : ℕ) → (S₊ (suc n) → S₊ (suc n)) → ℕ → Type₀
Incidence n u d = T.∥ Σ[ p ∈ u (ptSn (suc n)) ≡ ptSn (suc n) ] Degree n (u , p) d ∥₁

Size : (n : ℕ) → (S₊ (suc n) → S₊ (suc n)) → ℕ → Type₀
Size n u k = Exponent k (π'Gr 29 (P.cofib∙ (up 14 u)))

private
  F = ℤGroup/ 2
  bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
  bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl

  abstract
    eight : Exponent 2 (Stem.G 8 11)
    eight x = let e = BasisEight.eighth-stem 11 ; u = invEq (fst e) x in
      cong (pos 2 ℤ[ Stem.G 8 11 ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u (≡-× (bit (fst u)) (bit (snd u)))

    nine : (x : fst (Stem.G 9 10)) → pos 2 ℤ[ Stem.G 9 10 ]· x ≡ 1π' 30
    nine x = T.rec (ST.squash₂ _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Stem.G 9 10 ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 10)

  cancel : {a b : ℕ} → Inverse a b → (G : Group₀) (x : fst G) →
    pos a ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
    pos b ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)
  cancel (k , h) G x p q = sym (h G x p) ∙ cong (pos k ℤ[ G ]·_) q ∙ rUnitℤ· G (pos k)

  once : (G : Group₀) (x : fst G) → x ≡ GroupStr.1g (snd G) → Period 1 G x
  once G x e = cong (pos 1 ℤ[ G ]·_) e ∙ rUnitℤ· G (pos 1)

module Two (u : S₊ 3 → S₊ 3) where
  module A = M.At 27 15 (up 13 u) (3 , refl)
  module Based (p : u (ptSn 3) ≡ ptSn 3) (q : Degree 2 (u , p) 2) where
    module B = A.DegreeMap (2 , refl) (3 , refl) 2 (suspend-degree 14 2 2 (u , p) q)
    abstract
      size : Size 2 u 1
      size = A.bound 1 1
        (λ x → once A.G (fst A.b x) (cancel (inverse 3 2 2 1 refl) A.G (fst A.b x)
          (send {n = 3} A.b x (Chart.period 2 _ (ThirteenComplete.stable 2) x)) (B.low x)))
        (λ x _ → isContr→isProp (TwelfthStable.stable 3) _ _)

  bound : Incidence 2 u 2 → Size 2 u 1
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Three (u : S₊ 5 → S₊ 5) where
  module A = M.At 27 17 (up 13 u) (7 , refl)
  module Based (p : u (ptSn 5) ≡ ptSn 5) (q : Degree 4 (u , p) 3) where
    module B = A.DegreeMap (6 , refl) (7 , refl) 3 (suspend-degree 14 4 3 (u , p) q)
    abstract
      size : Size 4 u 9
      size = A.bound 3 3 B.low B.high

  bound : Incidence 4 u 3 → Size 4 u 9
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Four (u : S₊ 7 → S₊ 7) where
  module A = M.At 27 19 (up 13 u) (11 , refl)
  module Based (p : u (ptSn 7) ≡ ptSn 7) (q : Degree 6 (u , p) 4) where
    module B = A.DegreeMap (10 , refl) (11 , refl) 4 (suspend-degree 14 6 4 (u , p) q)
    abstract
      size : Size 6 u 4
      size = A.bound 2 2 (λ x → send {n = 2} A.b x (nine x)) (λ x _ → eight x)

  bound : Incidence 6 u 4 → Size 6 u 4
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Five (u : S₊ 9 → S₊ 9) where
  module A = M.At 27 21 (up 13 u) (15 , refl)
  module Based (p : u (ptSn 9) ≡ ptSn 9) (q : Degree 8 (u , p) 5) where
    module B = A.DegreeMap (14 , refl) (15 , refl) 5 (suspend-degree 14 8 5 (u , p) q)
    abstract
      size : Size 8 u 5
      size = A.bound 5 1 B.low (λ x t → once A.H x
        (cancel (inverse 2 5 1 2 refl) A.H x (D.sixth 15 x) (B.high x t)))

  bound : Incidence 8 u 5 → Size 8 u 5
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Six (u : S₊ 11 → S₊ 11) where
  module A = M.At 27 23 (up 13 u) (19 , refl)
  module Based (p : u (ptSn 11) ≡ ptSn 11) (q : Degree 10 (u , p) 6) where
    module B = A.DegreeMap (18 , refl) (19 , refl) 6 (suspend-degree 14 10 6 (u , p) q)
    abstract
      size : Size 10 u 1
      size = A.bound 1 1
        (λ x → send {n = 1} A.b x (isContr→isProp (fifth-stem 18) _ _))
        (λ x _ → isContr→isProp (fourth-stem 19) _ _)

  bound : Incidence 10 u 6 → Size 10 u 1
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Seven (u : S₊ 13 → S₊ 13) where
  module A = M.At 27 25 (up 13 u) (23 , refl)
  module Based (p : u (ptSn 13) ≡ ptSn 13) (q : Degree 12 (u , p) 7) where
    module B = A.DegreeMap (22 , refl) (23 , refl) 7 (suspend-degree 14 12 7 (u , p) q)
    abstract
      size : Size 12 u 1
      size = A.bound 1 1
        (λ x → once A.G (fst A.b x) (cancel (inverse 24 7 7 2 refl) A.G (fst A.b x)
          (send {n = 24} A.b x (Chart.period 23 _ (third-stem 22) x)) (B.low x)))
        (λ x t → once A.H x (cancel (inverse 2 7 1 3 refl) A.H x (D.second 23 x) (B.high x t)))

  bound : Incidence 12 u 7 → Size 12 u 1
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }

module Eight (u : S₊ 15 → S₊ 15) where
  module A = M.At 27 27 (up 13 u) (27 , refl)
  module Based (p : u (ptSn 15) ≡ ptSn 15) (q : Degree 14 (u , p) 8) where
    module B = A.DegreeMap (26 , refl) (27 , refl) 8 (suspend-degree 14 14 8 (u , p) q)
    abstract
      size : Size 14 u 2
      size = MooreIncidence.Pair.First.first 27 (up 13 u) (27 , refl) (27 , refl)
        7 (suspend-degree 14 14 8 (u , p) q) (D.first 26)

  bound : Incidence 14 u 8 → Size 14 u 2
  bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) → Based.size p q }
