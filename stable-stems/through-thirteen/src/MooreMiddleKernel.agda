{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreMiddleKernel where

-- The two upper-cell projections have common kernel exactly ⟨iε⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isInIm)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import SuspendedClasses using (pointed)
open import SpectrumCharts using (from-base)
open import StemEight using (q₊; i₊; module Cone)
open import EighthClassification using (cone)
import ConeMarked as M
import MooreEta as H
open import MooreEtaIso using (sphere)
open import MooreDetector using (put)
open import MooreEtaCell using (Target; forget)
open import MooreEtaCellDouble using (root; shift; send; bottom; twice)
import MooreEtaCellExtension as E
open import MooreMiddleCell
open IsGroupHom

private
  module Pull {A B C : Group₀} (f : GroupHom B A) (g : GroupHom A C)
    (test : fst A → Type₀) (transport-test : (x y : fst A) → x ≡ y → test x → test y) where

    abstract
      along : (z : fst A) → isInIm f z → isInKer g z →
        ((x : fst B) → isInKer g (fst f x) → T.∥ test (fst f x) ∥₁) → T.∥ test z ∥₁
      along z h k v = T.rec T.squash₁ (λ { (x , p) →
        T.map (transport-test (fst f x) z p) (v x (cong (fst g) p ∙ k)) }) h

  module Double {A B : Group₀} (f : GroupHom B A) (v : fst B) (s : fst A)
    (h : pos 2 ℤ[ A ]· fst f v ≡ s) where
    abstract
      cases : (x : fst A) (y : fst B) → fst f y ≡ x →
        (y ≡ GroupStr.1g (snd B)) ⊎ (y ≡ pos 2 ℤ[ B ]· v) →
        (x ≡ GroupStr.1g (snd A)) ⊎ (x ≡ s)
      cases x y e = Sum.rec
        (λ p → Sum.inl (sym e ∙ cong (fst f) p ∙ pres1 (snd f)))
        (λ p → Sum.inr (sym e ∙ cong (fst f) p ∙ homPresℤ· f v (pos 2) ∙ h))


private
  module A = GroupStr (snd Target)
  j = PointedArrow.quotient M.η₁₀
  G₈ = π'Gr 17 (S₊∙ 10)
  e = fst (from-base 8 1)
  t = fst sphere

Either : fst Target → Type₀
Either x = (x ≡ A.1g) ⊎ (x ≡ shift)

private
  abstract
    composite : (x : fst G₈) → fst q₊ (fst i₊ x) ≡ 1π' 18
    composite = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      pointed (isConnectedSubtr 3 10 (sphereConnected 12)) (M.q ∘∙ (j ∘∙ f))
        (const∙ _ _) (funExt λ _ → sym (merid (pt (S₊∙ 11))))

    from-eight : (x : fst G₈) → Either (fst forget (fst put x))
    from-eight x = Double.cases send Cone.Vν shift twice
      (fst forget (fst put x)) (fst i₊ x) (bottom x)
      (cone (fst i₊ x) (composite x))

    transport-axis : (x y : fst Target) → x ≡ y → Either x → Either y
    transport-axis x y p = Sum.rec (λ q → Sum.inl (sym p ∙ q)) (λ q → Sum.inr (sym p ∙ q))

    on-bottom : (v : fst H.D) → Either (fst forget (fst H.include v))
    on-bottom v = transport-axis (fst forget (fst put (invEq e (invEq t v)))) (fst forget (fst H.include v))
      (cong (λ w → fst forget (fst H.include w))
        (cong (fst t) (secEq e (invEq t v)) ∙ secEq t v))
      (from-eight (invEq e (invEq t v)))

    from-moore : (x : fst H.H) → isInKer middle (fst forget x) → T.∥ Either (fst forget x) ∥₁
    from-moore x h = T.map (λ { (v , p) → transport-axis (fst forget (fst H.include v)) (fst forget x) (cong (fst forget) p) (on-bottom v) })
      (H.exact x (sym (extends x) ∙ h))

abstract
  both : (z : fst Target) → isInKer E.top z → isInKer middle z → T.∥ Either z ∥₁
  both z h k = Pull.along forget middle Either transport-axis z (E.exact z h) k from-moore
