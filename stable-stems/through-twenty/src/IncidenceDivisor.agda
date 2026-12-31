{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IncidenceDivisor where

-- A detector of order p forces every spherical degree to be a
-- multiple of p. An attaching class of degree mp then sends the
-- m-fold image back to the preceding skeleton.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; suc; _·_; ·-comm; ·-assoc)
open import Cubical.Data.Nat.Mod using (_mod_; mod<; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; pos+)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·-negsuc; distrℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CellObstruction using (module Arithmetic)
open IsGroupHom

Residues : ℕ → Type₁
Residues p = (i : Fin p) → (fst i ≡ 0) ⊎ Inverse p (fst i)

five : Residues 5
five (0 , _) = inl refl
five (1 , _) = inr (inverse 5 1 1 0 refl)
five (2 , _) = inr (inverse 5 2 3 1 refl)
five (3 , _) = inr (inverse 5 3 2 1 refl)
five (4 , _) = inr (inverse 5 4 4 3 refl)
five (5 , ())

module At (r : ℕ) (prime : Residues (suc r)) where
  p = suc r
  private
    module Exact (H : Group₀) (x : fst H)
      (period : pos p ℤ[ H ]· x ≡ GroupStr.1g (snd H))
      (nonzero : ¬ (x ≡ GroupStr.1g (snd H))) where
      private module A = GroupStr (snd H)
      abstract
        reduce : (a : ℕ) → pos a ℤ[ H ]· x ≡ pos (a mod p) ℤ[ H ]· x
        reduce a = cong (λ n → pos n ℤ[ H ]· x) (sym (≡remainder+quotient p a))
          ∙ cong (_ℤ[ H ]· x) (pos+ (a mod p) (p · k))
          ∙ distrℤ· H x (pos (a mod p)) (pos (p · k))
          ∙ cong ((pos (a mod p) ℤ[ H ]· x) A.·_)
              (cong (λ n → pos n ℤ[ H ]· x) (·-comm p k)
                ∙ multiply H x k p ∙ cong (pos k ℤ[ H ]·_) period ∙ rUnitℤ· H (pos k))
          ∙ A.·IdR _
          where k : ℕ
                k = quotient a / p

        divides : (a : ℕ) → pos a ℤ[ H ]· x ≡ A.1g → p · (quotient a / p) ≡ a
        divides a t with prime (a mod p , <→<ᵗ (mod< r a))
        ... | inl z = cong (λ i → i + p · (quotient a / p)) (sym z)
          ∙ ≡remainder+quotient p a
        ... | inr (j , inv) = Empty.rec (nonzero (sym (inv H x period)
          ∙ cong (pos j ℤ[ H ]·_) (sym (reduce a) ∙ t) ∙ rUnitℤ· H (pos j)))

  module From (m : ℕ) {C S R D : Group₀} (c : Comm S) (u : fst S)
    (q : GroupHom C S) (h : GroupHom C R) (d : GroupHom S D)
    (period : pos p ℤ[ D ]· fst d u ≡ GroupStr.1g (snd D))
    (nonzero : ¬ isInKer d u) where
    private
      module A = GroupStr (snd C)
      module B = GroupStr (snd S)
      module J = GroupStr (snd R)
      module E = Exact D (fst d u) period nonzero

      Correction : fst S → Type₀
      Correction y = Σ[ z ∈ fst C ] (fst q z ≡ y) × isInKer h z

      abstract
        negate : {y : fst S} → Correction y → Correction (B.inv y)
        negate (z , a , b) = A.inv z , (presinv (snd q) _ ∙ cong B.inv a) ,
          presinv (snd h) _ ∙ cong J.inv b ∙ GroupTheory.inv1g R

        positive : (a : ℤ) → Correction (a ℤ[ S ]· u) → Correction (pos (abs a) ℤ[ S ]· u)
        positive (pos _) t = t
        positive (negsuc k) t = subst Correction
          (cong B.inv (ℤ·-negsuc S k u) ∙ GroupTheory.invInv S _) (negate t)

    module With (t : Correction (pos (m · p) ℤ[ S ]· u)) where
      private
        abstract
          multiple : (a : ℕ) → pos a ℤ[ D ]· fst d u ≡ GroupStr.1g (snd D) →
            Correction (pos m ℤ[ S ]· (pos a ℤ[ S ]· u))
          multiple a e = pos k ℤ[ C ]· fst t ,
            (homPresℤ· q _ (pos k) ∙ cong (pos k ℤ[ S ]·_) (fst (snd t))
              ∙ sym (multiply S u k (m · p))
              ∙ cong (λ n → pos n ℤ[ S ]· u)
                (·-comm k (m · p) ∙ sym (·-assoc m p k) ∙ cong (m ·_) (E.divides a e))
              ∙ multiply S u m a) ,
            homPresℤ· h _ (pos k) ∙ cong (pos k ℤ[ R ]·_) (snd (snd t)) ∙ rUnitℤ· R (pos k)
            where k : ℕ
                  k = quotient a / p

          signed : (a : ℤ) → a ℤ[ D ]· fst d u ≡ GroupStr.1g (snd D) →
            Correction (pos m ℤ[ S ]· (a ℤ[ S ]· u))
          signed (pos k) e = multiple k e
          signed (negsuc k) e = subst Correction
            (sym (presinv (snd (Torsion.scale S c m)) _) ∙ cong (pos m ℤ[ S ]·_) (sym (ℤ·-negsuc S k u)))
            (negate (multiple (suc k) (Arithmetic.positive D (fst d u) (negsuc k) e)))

      abstract
        reduce-degree : (x : fst C) (a : ℤ) → fst q x ≡ a ℤ[ S ]· u → isInKer d (fst q x) →
          Σ[ y ∈ fst C ] isInKer q y × (fst h y ≡ pos m ℤ[ R ]· fst h x)
        reduce-degree x a e vanishes =
          let z , b , j = signed a (sym (homPresℤ· d u a) ∙ cong (fst d) (sym e) ∙ vanishes)
              v = pos m ℤ[ C ]· x
          in v A.· A.inv z ,
             (pres· (snd q) _ _ ∙ cong₂ B._·_
                (homPresℤ· q _ (pos m) ∙ cong (pos m ℤ[ S ]·_) e)
                (presinv (snd q) _ ∙ cong B.inv b) ∙ B.·InvR _) ,
             pres· (snd h) _ _ ∙ cong₂ J._·_ (homPresℤ· h _ (pos m))
               (presinv (snd h) _ ∙ cong J.inv j ∙ GroupTheory.inv1g R) ∙ J.·IdR _

    abstract
      normalize : (z : fst C) (a : ℤ) → abs a ≡ m · p → fst q z ≡ a ℤ[ S ]· u →
        isInKer h z → Correction (pos (m · p) ℤ[ S ]· u)
      normalize z a b e t = subst (λ n → Correction (pos n ℤ[ S ]· u)) b (positive a (z , e , t))
