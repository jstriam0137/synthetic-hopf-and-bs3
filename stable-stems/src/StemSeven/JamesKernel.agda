{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesKernel where

-- The explicit attaching class generates the full kernel of the
-- comparison π₁₁(J₂(S⁴)) → π₁₂(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (fiber; idEquiv; invEq; secEq; retEq)
open import Cubical.Data.Int using (ℤ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection; isConnectedFunSubtr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as B
import StemSeven.JamesCover as C
import StemSeven.JamesFinite as F
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesTop as T
open import StemSeven.JamesInteger using (G; project; project-hom; bottom; word)

module M = T.J₂
A = π'Gr 10 J.stage
S = π'Gr 10 M.stage
attaching : fst A
attaching = ST.∣ B.third-attaching ∣₂
forget = J.Q.fib→A 10
Lifts : Type₀
Lifts = fiber (fst forget) attaching
switch = π'∘∙Hom 10 J.identity
generator : fst S
generator = fst switch attaching

private
  open IsGroupHom
  module L = C.K.LES
  e : J.stage ≃∙ M.stage
  e = idEquiv _ , snd J.identity
  eq = fst (π'Iso 10 e)
  E = suspMapπ'Hom {A = S₊∙ 7} 10
  step = L.A→B 10
  read₃ = π'∘∙Hom 10 F.read-three
  read = π'∘∙Hom 10 J.read-word
  into = π'∘∙Hom 10 C.pointed-cover
  inc = L.fib→A 10
  via = compGroupHom into inc
  id₁₁ : π' 11 (S₊∙ 11)
  id₁₁ = ST.∣ idfun∙ (S₊∙ 11) ∣₂

  abstract
    compose : (x : fst A) → fst read₃ (fst step x) ≡ fst read x
    compose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (sym (∘∙-assoc F.read-three N.include f) ∙ cong (_∘∙ f) N.read-agrees)

    at-one : fst via id₁₁ ≡ attaching
    at-one = cong (fst inc) (cong ST.∣_∣₂ (∘∙-idˡ C.pointed-cover))
      ∙ cong ST.∣_∣₂ C.project-cover

    step-span : (x : fst A) → isInKer step x →
      PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ A ]· attaching ≡ x) ∥₁
    step-span x p = PT.rec PT.squash₁ (λ { (y , q) → PT.map (λ { (a , r) →
      let h = πₙ'Sⁿ-gen-by-idfun 10 a in
      fst h , cong (fst h ℤ[ A ]·_) (sym at-one)
        ∙ sym (homPresℤ· via id₁₁ (fst h)) ∙ cong (fst via) (sym (snd h))
        ∙ cong (fst inc) r ∙ q })
      (post-surjective 10 C.pointed-cover C.pointed-cover-connected y) })
      (L.Ker-A→B⊂Im-fib→A 10 x p)

    read-span : (x : fst A) → isInKer read x →
      PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ A ]· attaching ≡ x) ∥₁
    read-span x p = step-span x (post-injective 10 F.read-three
      (isConnectedFunSubtr 13 3 _ F.read-three-connected) (fst step x) (compose x ∙ p))

    square : (x : fst A) →
      fst T.Real.realize (fst switch x) ≡ Iso.fun (fst T.Real.adj) (fst read x)
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong (Iso.fun (fst T.Real.adj)) (cong ST.∣_∣₂ (sym (∘∙-assoc M.read J.identity f)))

    from-read : (x : fst A) → isInKer T.Real.realize (fst switch x) → isInKer read x
    from-read x p = sym (Iso.ret (fst T.Real.adj) (fst read x))
      ∙ cong (Iso.inv (fst T.Real.adj)) (sym (square x) ∙ p ∙ sym (pres1 (snd T.Real.adj)))
      ∙ Iso.ret (fst T.Real.adj) (1π' 11)

abstract
  span : (x : π' 11 M.stage) → isInKer T.Real.realize x →
    PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ S ]· generator ≡ x) ∥₁
  span x p = PT.map (λ { (z , q) → z , sym (homPresℤ· switch attaching z)
    ∙ cong (fst switch) q ∙ secEq eq x })
    (read-span (invEq eq x) (from-read _ (cong (fst T.Real.realize) (secEq eq x) ∙ p)))

  generator-zero : isInKer T.Real.realize generator
  generator-zero = square attaching
    ∙ cong (Iso.fun (fst T.Real.adj)) (cong ST.∣_∣₂ B.read-third-null)
    ∙ pres1 (snd T.Real.adj)

  on-bottom : (x : π' 11 (S₊∙ 4))
    → fst project-hom (fst bottom x) ≡ fst (M.Q.A→B 10) x
  on-bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (sym (∘∙-assoc project J.bottom f) ∙ cong (_∘∙ f)
      (ΣPathP (refl , sym (lUnit _))))

  triangle : (x : fst G) → fst project-hom x ≡ fst switch (fst forget x)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (cong (_∘∙ f) (sym align) ∙ ∘∙-assoc J.identity (fst , refl) f)
    where
    align : J.identity ∘∙ (fst , refl) ≡ project
    align = ΣPathP (refl , sym (lUnit _))

  over : (p : Lifts) → fst project-hom (fst p) ≡ generator
  over p = triangle (fst p) ∙ cong (fst switch) (snd p)

  killed : (p : Lifts) → isInKer word (fst p)
  killed p = cong (fst T.Real.realize) (over p) ∙ generator-zero

  higher : isContr (π' 11 (S₊∙ 7)) → isContr (π' 12 (S₊∙ 8))
  higher c = 1π' 12 , ST.elim (λ _ → ST.isSetPathImplicit) λ f → PT.rec (ST.squash₂ _ _)
    (λ { (g , p) → sym (pres1 (snd E))
      ∙ cong (fst E) (isContr→isProp c (1π' 11) ST.∣ g ∣₂)
      ∙ cong ST.∣_∣₂ p })
    (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 10 6) f)

  inject : isContr (π' 12 (S₊∙ 8)) → isInjective forget
  inject c x p = PT.rec (ST.squash₂ _ _)
    (λ { (y , q) → sym q ∙ cong (fst (J.Q.B→fib 10)) (isContr→isProp c y (1π' 12))
      ∙ pres1 (snd (J.Q.B→fib 10)) })
    (J.Q.Ker-fib→A⊂Im-B→fib 10 x p)

  project-injective : isContr (π' 11 (S₊∙ 7)) → isInjective project-hom
  project-injective c x p = inject (higher c) x (sym (retEq eq (fst forget x))
    ∙ cong (invEq eq) (sym (triangle x) ∙ p ∙ sym (pres1 (snd switch))) ∙ retEq eq (1π' 11))
