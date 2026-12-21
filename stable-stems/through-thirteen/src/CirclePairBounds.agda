{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CirclePairBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- π₂₈ of the seven suspended Moore quotients, in increasing order.
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.TorsionTransfer using (inverse; Inverse)
open import StemThree.BoundTransfers using (equivalence-bound; fin-bound; group-equiv-bound)
open import StableStems.Third using (third-stem)
open import StableStems.SeventhRange using (seventh-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send)
open import CellObstruction using (Degree)
open import EnhancedDegrees using (suspend-degree)
import EnhancedDegrees as D
import EighthClassification as BasisEight
import NineClassification as N
import TenthComplete
import CubicMarked
import TwelfthStable
import MooreCounts as C
import MooreCardinality as M

Incidence : (n : ℕ) → (S₊ (suc n) → S₊ (suc n)) → ℕ → Type₀
Incidence n u d = T.∥ Σ[ p ∈ u (ptSn (suc n)) ≡ ptSn (suc n) ] Degree n (u , p) d ∥₁

Size : (n : ℕ) → (S₊ (suc n) → S₊ (suc n)) → ℕ → Type₀
Size n u k = Bound k (π' 28 (P.cofib∙ (up 13 u)))

private
  module Upper₂ = C.Cyclic 1 252 503 refl (CubicMarked.Integral.stable 3)
  module Lower₃ = C.Cyclic 2 2 5 refl (TenthComplete.stable 6)
  module Upper₄ = C.Cyclic 3 60 239 refl (seventh-stem 11)
  module Upper₆ = C.Cyclic 5 4 23 refl (third-stem 19)

  F = ℤGroup/ 2
  bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
  bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl

  abstract
    small : Bound 4 (fst (Stem.G 8 10))
    small = group-equiv-bound (BasisEight.eighth-stem 10)
      (equivalence-bound (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2}))) (fin-bound 4))

    nine : (x : fst (Stem.G 9 7)) → pos 2 ℤ[ Stem.G 9 7 ]· x ≡ 1π' 27
    nine x = T.rec (ST.squash₂ _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Stem.G 9 7 ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 7)

  cancel : {a b : ℕ} → Inverse a b → (G : Group₀) (x : fst G) →
    pos a ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
    pos b ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)
  cancel (k , h) G x p q = sym (h G x p) ∙ cong (pos k ℤ[ G ]·_) q ∙ rUnitℤ· G (pos k)

module Two (u : S₊ 3 → S₊ 3) where
  module A = M.At 14 (up 12 u) (3 , refl)
  module Based (p : u (ptSn 3) ≡ ptSn 3) (q : Degree 2 (u , p) 2) where
    module B = A.DegreeMap (2 , refl) (3 , refl) 2 (suspend-degree 13 2 2 (u , p) q)
    abstract
      size : Size 2 u 2
      size = A.combine 1 2
        (C.constant {G = A.G} (fst A.b) (λ x → cong (fst A.b) (isContr→isProp (TwelfthStable.stable 2) x (1π' 28)) ∙ pres1 (snd A.b)))
        (λ X h t → Upper₂.top h (λ x → B.high (h x) (t x)))

  bound : Incidence 2 u 2 → Size 2 u 2
  bound = T.rec (isPropBound 2 _) λ { (p , q) → Based.size p q }

module Three (u : S₊ 5 → S₊ 5) where
  module A = M.At 16 (up 12 u) (7 , refl)
  module Based (p : u (ptSn 5) ≡ ptSn 5) (q : Degree 4 (u , p) 3) where
    module B = A.DegreeMap (6 , refl) (7 , refl) 3 (suspend-degree 13 4 3 (u , p) q)
    abstract
      size : Size 4 u 3
      size = A.combine 3 1
        (Lower₃.bottom A.b B.low)
        (λ X h t → C.constant {G = A.H} h (λ x → cancel (inverse 2 3 1 1 refl) A.H (h x) (nine _) (B.high (h x) (t x))))

  bound : Incidence 4 u 3 → Size 4 u 3
  bound = T.rec (isPropBound 3 _) λ { (p , q) → Based.size p q }

module Four (u : S₊ 7 → S₊ 7) where
  module A = M.At 18 (up 12 u) (11 , refl)
  module Based (p : u (ptSn 7) ≡ ptSn 7) (q : Degree 6 (u , p) 4) where
    module B = A.DegreeMap (10 , refl) (11 , refl) 4 (suspend-degree 13 6 4 (u , p) q)
    abstract
      size : Size 6 u 16
      size = A.combine 4 4
        (source-bound (fst A.b) small)
        (λ X h t → Upper₄.top h (λ x → B.high (h x) (t x)))

  bound : Incidence 6 u 4 → Size 6 u 16
  bound = T.rec (isPropBound 16 _) λ { (p , q) → Based.size p q }

module Five (u : S₊ 9 → S₊ 9) where
  module A = M.At 20 (up 12 u) (15 , refl)
  module Based (p : u (ptSn 9) ≡ ptSn 9) (q : Degree 8 (u , p) 5) where
    module B = A.DegreeMap (14 , refl) (15 , refl) 5 (suspend-degree 13 8 5 (u , p) q)
    abstract
      size : Size 8 u 1
      size = A.combine 1 1
        (C.constant {G = A.G} (fst A.b) (λ x → cancel (inverse 2 5 1 2 refl) A.G (fst A.b x) (send {n = 2} A.b x (D.sixth 14 x)) (B.low x)))
        (λ X h t → C.constant {G = A.H} h (λ x → isContr→isProp (fifth-stem 15) _ _))

  bound : Incidence 8 u 5 → Size 8 u 1
  bound = T.rec (isPropBound 1 _) λ { (p , q) → Based.size p q }

module Six (u : S₊ 11 → S₊ 11) where
  module A = M.At 22 (up 12 u) (19 , refl)
  module Based (p : u (ptSn 11) ≡ ptSn 11) (q : Degree 10 (u , p) 6) where
    module B = A.DegreeMap (18 , refl) (19 , refl) 6 (suspend-degree 13 10 6 (u , p) q)
    abstract
      size : Size 10 u 6
      size = A.combine 1 6
        (C.constant {G = A.G} (fst A.b) (λ x → cong (fst A.b) (isContr→isProp (fourth-stem 18) x (1π' 28)) ∙ pres1 (snd A.b)))
        (λ X h t → Upper₆.top h (λ x → B.high (h x) (t x)))

  bound : Incidence 10 u 6 → Size 10 u 6
  bound = T.rec (isPropBound 6 _) λ { (p , q) → Based.size p q }

module Seven (u : S₊ 13 → S₊ 13) where
  module A = M.At 24 (up 12 u) (23 , refl)
  module Based (p : u (ptSn 13) ≡ ptSn 13) (q : Degree 12 (u , p) 7) where
    module B = A.DegreeMap (22 , refl) (23 , refl) 7 (suspend-degree 13 12 7 (u , p) q)
    abstract
      size : Size 12 u 1
      size = A.combine 1 1
        (C.constant {G = A.G} (fst A.b) (λ x → cancel (inverse 2 7 1 3 refl) A.G (fst A.b x) (send {n = 2} A.b x (D.second 22 x)) (B.low x)))
        (λ X h t → C.constant {G = A.H} h (λ x → cancel (inverse 2 7 1 3 refl) A.H (h x) (D.first 23 _) (B.high (h x) (t x))))

  bound : Incidence 12 u 7 → Size 12 u 1
  bound = T.rec (isPropBound 1 _) λ { (p , q) → Based.size p q }

module Eight (u : S₊ 15 → S₊ 15) where
  module A = M.At 26 (up 12 u) (27 , refl)
  module Based (p : u (ptSn 15) ≡ ptSn 15) (q : Degree 14 (u , p) 8) where
    module B = A.DegreeMap (26 , refl) (27 , refl) 8 (suspend-degree 13 14 8 (u , p) q)
    unit = ST.∣ idfun∙ (S₊∙ 28) ∣₂
    abstract
      size : Size 14 u 8
      size = A.combine 8 1
        (C.generated {G = A.G} (fst A.b) 7 (fst A.b unit) (B.low unit) (λ x → let k , e = πₙ'Sⁿ-gen-by-idfun 27 x in T.∣ k , sym (cong (fst A.b) e ∙ homPresℤ· A.b unit k) ∣₁))
        (λ X h t → C.constant {G = A.H} h (λ x → isContr→isProp (connected-pi'-contractible {A = S₊∙ 28} 26 (sphereConnected 28)) _ _))

  bound : Incidence 14 u 8 → Size 14 u 8
  bound = T.rec (isPropBound 8 _) λ { (p , q) → Based.size p q }
