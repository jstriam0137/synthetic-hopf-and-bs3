{-# OPTIONS --safe --cubical --guardedness #-}
module BinaryExponent where

-- Transfer an exponent through two exact sequences. The first
-- comparison can have a divisible kernel. The second can have a
-- kernel of bounded exponent, including a nontrivial odd part.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_; _·_; ·-comm; ·-identityˡ; ·-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; two; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

Exponent : (G : Group₀) → ℕ → Type₀
Exponent G m = (n : ℕ) (x : fst G) → Period (2 ^ n) G x → Period m G x

abstract
  commute : (G : Group₀) (m n : ℕ) (x : fst G) →
    pos m ℤ[ G ]· (pos n ℤ[ G ]· x) ≡ pos n ℤ[ G ]· (pos m ℤ[ G ]· x)
  commute G m n x = sym (multiply G x m n)
    ∙ cong (λ k → pos k ℤ[ G ]· x) (·-comm m n) ∙ multiply G x n m

  times : (G : Group₀) (m n : ℕ) (x : fst G) → Period n G x → Period n G (pos m ℤ[ G ]· x)
  times G m n x q = commute G n m x ∙ cong (pos m ℤ[ G ]·_) q ∙ rUnitℤ· G (pos m)

  cancel : {G : Group₀} → ((x : fst G) → Period 2 G x → x ≡ GroupStr.1g (snd G)) →
    (k : ℕ) (x : fst G) → Period (2 ^ k) G x → x ≡ GroupStr.1g (snd G)
  cancel {G} c zero x q = sym (GroupStr.·IdR (snd G) x) ∙ q
  cancel {G} c (suc k) x q = cancel {G} c k x (c _ (sym (multiply G x 2 (2 ^ k)) ∙ q))

  coprime : (G : Group₀) (r k : ℕ) (x : fst G) →
    Period (suc (2 · r)) G x → Period (2 ^ k) G x → x ≡ GroupStr.1g (snd G)
  coprime G r zero x t q = sym (GroupStr.·IdR (snd G) x) ∙ q
  coprime G r (suc k) x t q = coprime G r k x t
    (sym (snd (two r) G _ (times G (2 ^ k) (suc (2 · r)) x t))
      ∙ cong (pos (suc r) ℤ[ G ]·_) (sym (multiply G x 2 (2 ^ k)) ∙ q) ∙ rUnitℤ· G (pos (suc r)))

module Comparison {A B D : Group₀} (c : Comm A)
  (j : GroupHom A B) (d : GroupHom B D)
  (exact : (x : fst B) → isInKer d x → isInIm j x)
  (divide : (x : fst A) → isInKer j x →
    T.∥ Σ[ y ∈ fst A ] isInKer j y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁)
  (faithful : (x : fst D) → Period 2 D x → x ≡ GroupStr.1g (snd D)) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    abstract
      root : (n : ℕ) (x : fst A) → isInKer j x →
        T.∥ Σ[ y ∈ fst A ] isInKer j y × (pos (2 ^ n) ℤ[ A ]· y ≡ x) ∥₁
      root zero x p = T.∣ x , p , A.·IdR _ ∣₁
      root (suc n) x p = T.rec T.squash₁ (λ { (v , t , r) → T.map
        (λ { (y , e , b) → y , e , multiply A y 2 (2 ^ n) ∙ cong (pos 2 ℤ[ A ]·_) b ∙ r })
        (root n v t) }) (divide x p)

  abstract
    lift : (n : ℕ) (x : fst B) → Period (2 ^ n) B x →
      T.∥ Σ[ a ∈ fst A ] Period (2 ^ n) A a × (fst j a ≡ x) ∥₁
    lift n x p = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (y , e , b) →
      let h = Torsion.scale A c (2 ^ n)
      in v A.· A.inv y ,
        (pres· (snd h) v (A.inv y) ∙ cong₂ A._·_ (sym b) (presinv (snd h) y) ∙ A.·InvR _) ,
        (pres· (snd j) v (A.inv y) ∙ cong₂ B._·_ t
          (presinv (snd j) y ∙ cong B.inv e ∙ GroupTheory.inv1g B) ∙ B.·IdR _) })
      (root n _ (homPresℤ· j v (pos (2 ^ n)) ∙ cong (pos (2 ^ n) ℤ[ B ]·_) t ∙ p)) })
      (exact x (cancel {G = D} faithful n _ (send {n = 2 ^ n} d x p)))

    carry : (m : ℕ) → Exponent A m → Exponent B m
    carry m e n x t = T.rec (B.is-set _ _) (λ { (a , p , r) →
      cong (pos m ℤ[ B ]·_) (sym r) ∙ send {n = m} j a (e n a p) }) (lift n x t)

module Projection {B R : Group₀} (i : GroupHom B R)
  (twice : (y : fst R) → isInIm i (pos 2 ℤ[ R ]· y))
  (a r : ℕ) (kernel : (v : fst B) → isInKer i v → Period ((2 ^ a) · suc (2 · r)) B v) where
  private
    s = suc (2 · r)
    abstract
      power : (a n : ℕ) → 2 ^ (a + n) ≡ (2 ^ a) · (2 ^ n)
      power zero n = sym (·-identityˡ _)
      power (suc a) n = cong (2 ·_) (power a n) ∙ ·-assoc 2 (2 ^ a) (2 ^ n)

      grow : (a n : ℕ) (x : fst B) → Period (2 ^ n) B (pos (2 ^ a) ℤ[ B ]· x) →
        Period (2 ^ (a + n)) B x
      grow a n x p = cong (λ k → pos k ℤ[ B ]· x) (power a n)
        ∙ multiply B x (2 ^ a) (2 ^ n) ∙ commute B (2 ^ a) (2 ^ n) x ∙ p

      enlarge : (n : ℕ) (v : fst B) → Period (2 ^ n) R (fst i v) →
        Period (2 ^ (a + n)) B (pos s ℤ[ B ]· v)
      enlarge n v p = grow a n _ (commute B (2 ^ n) (2 ^ a) _
        ∙ cong (pos (2 ^ a) ℤ[ B ]·_) (commute B (2 ^ n) s v)
        ∙ sym (multiply B (pos (2 ^ n) ℤ[ B ]· v) (2 ^ a) s)
        ∙ kernel _ (homPresℤ· i v (pos (2 ^ n)) ∙ p))

  abstract
    carry : (m : ℕ) → Exponent B m → Exponent R (m · 2)
    carry m e n x p = T.rec (GroupStr.is-set (snd R) _ _) (λ { (v , t) →
      multiply R x m 2 ∙ cong (pos m ℤ[ R ]·_) (sym t)
      ∙ coprime R r n _ (commute R s m (fst i v)
         ∙ cong (pos m ℤ[ R ]·_) (sym (homPresℤ· i v (pos s)))
         ∙ send {n = m} i _ (e (a + n) _ (enlarge n v (cong (pos (2 ^ n) ℤ[ R ]·_) t ∙ times R 2 (2 ^ n) x p))))
        (times R m (2 ^ n) _ (cong (pos (2 ^ n) ℤ[ R ]·_) t ∙ times R 2 (2 ^ n) x p)) }) (twice x)
