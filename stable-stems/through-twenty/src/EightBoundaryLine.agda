{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightBoundaryLine where

-- Work with an exact sequence represented by a comparison i : A → W.
-- On elements killed by eight, i is an equivalence. If eight distinct
-- elements of A die after suspension, and those in the kernel have
-- period four, the line missed by the boundary is the fourth-power line.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced; module Along)
import TorsionLifts
import BoundaryLine
open IsGroupHom

-- A small projection onto the binary subgroup, with no bound on k.
module Reduction {Y : Group₀} (c : Comm Y) (r : ℕ) (u : Inverse 8 r) (v : Inverse r 2)
  (bound : (x : fst Y) → Period (8 · r) Y x) where
  private
    module A = GroupStr (snd Y)
    s = Torsion.scale Y c 8
    t = Torsion.scale Y c 2
    abstract
      odd : (x : fst Y) → Period r Y (fst s x)
      odd x = sym (homPresℤ· s x (pos r)) ∙ sym (multiply Y x 8 r) ∙ bound x
      small : (k : ℕ) (x : fst Y) → Period r Y x → Period (2 ^ k) Y x → x ≡ A.1g
      small zero x p q = sym (A.·IdR x) ∙ q
      small (suc k) x p q = sym (snd v Y x p) ∙ cong (pos (fst v) ℤ[ Y ]·_)
        (small k (fst t x) (send {n = r} t x p)
          (sym (homPresℤ· t x (pos (2 ^ k))) ∙ sym (multiply Y x 2 (2 ^ k)) ∙ q))
        ∙ rUnitℤ· Y (pos (fst v))
  abstract
    drop : (k : ℕ) (x : fst Y) → Period (2 ^ k) Y x → Period 8 Y x
    drop k x q = small k (fst s x) (odd x) (send {n = 2 ^ k} s x q)
    reduced : Reduced 8 Y
    reduced x p = sym (snd u Y (fst s x) p)
      ∙ cong (pos (fst u) ℤ[ Y ]·_) (odd x) ∙ rUnitℤ· Y (pos (fst u))

  module Map {W : Group₀} (d : GroupHom Y W) where
    module Q = Torsion Y c 8
    include : GroupHom Q.group Y
    include = fst , makeIsGroupHom (λ _ _ → refl)
    f = compGroupHom include d
    abstract
      hit : (y : fst W) → Period 8 W y → isInIm d y → isInIm f y
      hit y p = T.map (λ { (z , a) → (pos (fst u) ℤ[ Y ]· (pos r ℤ[ Y ]· z) ,
        homPresℤ· s (pos r ℤ[ Y ]· z) (pos (fst u)) ∙ cong (pos (fst u) ℤ[ Y ]·_)
          (sym (multiply Y z 8 r) ∙ bound z) ∙ rUnitℤ· Y (pos (fst u))) ,
        homPresℤ· d _ (pos (fst u)) ∙ cong (pos (fst u) ℤ[ W ]·_)
          (homPresℤ· d z (pos r) ∙ cong (pos r ℤ[ W ]·_) a) ∙ snd u W y p })

module At {A W Y Z : Group₀} (ca : Comm A) (cw : Comm W) (cy : Comm Y)
  (i : GroupHom A W) (d : GroupHom Y W) (e : GroupHom A Z)
  (div : Divides 2 i) (red : Reduced 8 A)
  (previous : (a : fst A) → isInKer e a → isInIm d (fst i a))
  (next : (a : fst A) → isInIm d (fst i a) → isInKer e a)
  (r : ℕ) (u : Inverse 8 r) (v : Inverse r 2) (bound : (y : fst Y) → Period (8 · r) Y y)
  (line : Fin 8 → fst A) (distinct : {j k : Fin 8} → line j ≡ line k → j ≡ k)
  (killed : (j : Fin 8) → isInKer e (line j))
  (period : (j : Fin 8) → Period 8 A (line j))
  (four : (a : fst A) → Period 8 A a → isInKer e a → Period 4 A a) where
  module P = Reduction cy r u v bound
  private module D = P.Map d
  module Q = D.Q
  private
    module C = Along 8 ca cw i
      (TorsionLifts.combine i 2 4 div (TorsionLifts.combine i 2 2 div div)) red
    module U = GroupStr (snd Y)
    module V = GroupStr (snd W)
    module M = GroupStr (snd Q.group)
    value : Fin 8 → fst W
    value j = fst i (line j)

    abstract
      unique : {j k : Fin 8} → value j ≡ value k → j ≡ k
      unique {j} {k} t = distinct {j} {k} (cong fst (isInjective→isMono C.hom C.inject
        {line j , period j} {line k , period k} (kerGroup≡ C.Y.scale t)))

      hit : (j : Fin 8) → isInIm D.f (value j)
      hit j = D.hit _ (send {n = 8} i (line j) (period j)) (previous (line j) (killed j))

  abstract
    fourth : (y : fst Y) → Period 8 Y y → isInKer d (pos 4 ℤ[ Y ]· y)
    fourth y p = homPresℤ· d y (pos 4) ∙ T.rec (V.is-set _ _)
      (λ { (a , z) → cong (pos 4 ℤ[ W ]·_) (sym (cong fst z))
        ∙ send {n = 4} i (fst a) (four (fst a) (snd a) (next (fst a) T.∣ y , sym (cong fst z) ∣₁)) })
      (C.onto (fst d y , send {n = 8} d y p))

  module Point (small : Bound 16 (fst Q.group)) (z : fst Y)
    (eight : Period 8 Y z) (live : ¬ (pos 4 ℤ[ Y ]· z ≡ U.1g)) where
    q = pos 4 ℤ[ Y ]· z
    private
      two : Period 2 Y q
      two = sym (multiply Y z 2 4) ∙ eight
      b : fst Q.group
      b = q , sym (multiply Y z 8 4) ∙ multiply Y z 4 8
        ∙ cong (pos 4 ℤ[ Y ]·_) eight ∙ rUnitℤ· Y (pos 4)
      module B = BoundaryLine.At {n = 8} D.f small value unique hit b (fourth z eight)
        (kerGroup≡ Q.scale (cong (q U.·_) (sym (U.·IdR q)) ∙ two)) (λ p → live (cong fst p))

    abstract
      cases : (k : ℕ) (x : fst Y) → Period (2 ^ k) Y x → isInKer d x →
        T.∥ (x ≡ U.1g) ⊎ (x ≡ q) ∥₁
      cases k x p t = T.map (Sum.rec (λ l → Sum.inl (cong fst l)) (λ l → Sum.inr (cong fst l)))
        (B.cases (x , P.drop k x p) t)
