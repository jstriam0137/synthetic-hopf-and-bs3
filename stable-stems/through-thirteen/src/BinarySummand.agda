{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySummand where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Fin.Base using (fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension; kernel-read; extension-from-lift)
open IsGroupHom

-- Killing the first image leaves at most one new binary coordinate
-- when the second summand is cyclic and its double lands in the first.
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (ℤ·-negsuc)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.BoundTransfers using (image-two-candidates)

module Powers (G : Group₀) (x : fst G) (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)) where
  private
    module V = GroupStr (snd G)
    module U = GroupTheory G
    test : fst G → Type₀
    test y = (y ≡ V.1g) ⊎ (y ≡ x)
    square : x V.· x ≡ V.1g
    square = cong (x V.·_) (sym (V.·IdR x)) ∙ two

    positive : (n : ℕ) → test (pos n ℤ[ G ]· x)
    positive zero = inl refl
    positive (suc n) with positive n
    ... | inl p = inr (cong (x V.·_) p ∙ V.·IdR x)
    ... | inr p = inl (cong (x V.·_) p ∙ square)

  abstract
    cases : (k : ℤ) → test (k ℤ[ G ]· x)
    cases (pos n) = positive n
    cases (negsuc n) with positive (suc n)
    ... | inl p = inl (ℤ·-negsuc G n x ∙ cong V.inv p ∙ U.inv1g)
    ... | inr p = inr (ℤ·-negsuc G n x ∙ cong V.inv p ∙ sym (U.invUniqueR square))

abstract
  cyclic : {A G : Group₀} (f : GroupHom A G) (t : fst A) →
    ((x : fst A) → Σ[ k ∈ ℤ ] k ℤ[ A ]· t ≡ x) →
    pos 2 ℤ[ G ]· fst f t ≡ GroupStr.1g (snd G) → ImageBound 2 (fst f)
  cyclic {A} {G} f t generates two = image-two-candidates (fst f) (GroupStr.1g (snd G)) (fst f t)
    (λ x → let k , e = generates x in T.∣ subst (λ u → (u ≡ GroupStr.1g (snd G)) ⊎ (u ≡ fst f t))
      (sym (homPresℤ· f t k) ∙ cong (fst f) e) (Powers.cases G (fst f t) two k) ∣₁)

module Sum {A B X G : Group₀} (comm : Comm G) (h : GroupHom X G)
    (l : GroupHom A X) (r : GroupHom B X)
    (span : {D : Group₀} (f : GroupHom X D) →
      ((x : fst A) → isInKer f (fst l x)) → ((x : fst B) → isInKer f (fst r x)) →
      (x : fst X) → isInKer f x) where
  private
    L = compGroupHom l h
    R = compGroupHom r h
    module P = Cokernel L comm
    module U = GroupStr (snd P.Q)
    comm' : Comm P.Q
    comm' = SQ.elimProp2 {P = λ x y → x U.· y ≡ y U.· x} (λ _ _ → U.is-set _ _)
      (λ x y → cong (fst P.project) (comm x y))
    q = compGroupHom h P.project
    v = compGroupHom r q
    module D = Cokernel v comm'

    abstract
      hit : (x : fst X) → isInIm v (fst q x)
      hit x = D.kernel _ (span (compGroupHom q D.project)
        (λ a → cong (fst D.project) (P.kills _ T.∣ a , refl ∣₁) ∙ pres1 (snd D.project))
        (λ b → D.kills _ T.∣ b , refl ∣₁) x)

  abstract
    bound : {m : ℕ} → ImageBound m (fst L) → (t : fst B) →
      ((x : fst B) → Σ[ k ∈ ℤ ] k ℤ[ B ]· t ≡ x) →
      isInIm L (pos 2 ℤ[ G ]· fst R t) → ImageBound (2 · m) (fst h)
    bound {m} small t generates two = extension h q {m = 2} {n = m}
      (image-via (fst q) (fst v) hit (cyclic v t generates
        (sym (homPresℤ· P.project (fst R t) (pos 2)) ∙ P.kills _ two)))
      (image-via (kernel-read h q) (fst L) (λ { (x , p) → P.kernel (fst h x) p }) small)
