{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCyclic where

-- In degree eleven the third attaching sphere covers the entire
-- kernel of the realization of J₂(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import StemSeven.JamesBoundary using (third-attaching)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import StemSeven.JamesCover as C

H = π'Gr 10 J.stage
t : fst H
t = ∣ third-attaching ∣₂
read = π'∘∙Hom 10 J.read-word

private
  module A = C.K.LES
  V = π'Gr 10 (S₊∙ 11)
  b = π'∘∙Hom 10 third-attaching
  s = π'∘∙Hom 10 C.pointed-cover
  p = A.fib→A 10
  i = A.A→B 10
  g = π'∘∙Hom 10 F.read-three

  abstract
    agrees : (x : fst H) → fst read x ≡ fst g (fst i x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (cong (_∘∙ f) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include f)

    projects : (v : fst V) → fst p (fst s v) ≡ fst b v
    projects = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (sym (∘∙-assoc (fst , refl) C.pointed-cover f) ∙ cong (_∘∙ f) C.project-cover)

    multiple : (v : fst V) → Σ[ k ∈ ℤ ] fst b v ≡ k ℤ[ H ]· t
    multiple v = step (πₙ'Sⁿ-gen-by-idfun 10 v)
      where
      step : Σ[ k ∈ ℤ ] v ≡ k ℤ[ V ]· ∣ idfun∙ _ ∣₂ →
        Σ[ k ∈ ℤ ] fst b v ≡ k ℤ[ H ]· t
      step (k , r) = k , cong (fst b) r ∙ homPresℤ· b ∣ idfun∙ _ ∣₂ k
        ∙ cong (k ℤ[ H ]·_) (cong ∣_∣₂ (∘∙-idˡ third-attaching))

abstract
  cyclic : (x : fst H) → isInKer read x → T.∥ Σ[ k ∈ ℤ ] x ≡ k ℤ[ H ]· t ∥₁
  cyclic x z = T.rec T.squash₁ (λ { (v , q) → T.map
    (λ { (w , r) → fst (multiple w) , sym q ∙ cong (fst p) (sym r)
      ∙ projects w ∙ snd (multiple w) })
    (post-surjective 10 C.pointed-cover C.pointed-cover-connected v) })
    (A.Ker-A→B⊂Im-fib→A 10 x (post-injective 10 F.read-three
      (isConnectedFunSubtr 13 3 _ F.read-three-connected) _ (sym (agrees x) ∙ z)))
