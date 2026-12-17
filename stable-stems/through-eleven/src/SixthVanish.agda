{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthVanish where

-- The marked ν₇ extends across Cη₁₀. Every class on the bottom
-- cell maps to either zero or 2Vν₁₅ in that cofiber. The extension
-- sends V to π₁₅(S⁷), whose exponent is two. Thus ν₇ kills the
-- entire eighth stem already on S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import LowProducts using (ν; ν·η; module StableRight)
open import StemSeven.FourthStem using (q)
open import SuspensionComposition using (iterate; module Post)
open import SuspendedClasses using (pointed)
open import StemEight using (i₊; q₊; module Cone)
open import EighthClassification using (cone)
import ConeMarked as M
import SevenAlgebra
open ST using (∣_∣₂)
open IsGroupHom

post = π'∘∙Hom 17 (ν 2)

private
  module A = PointedArrow M.η₁₀
  i = A.quotient
  pre = StableRight.precompose 3 10 M.ν₁₅ (S₊∙ 7)
  Null = ν 2 ∘∙ M.η₁₀ ≡ const∙ _ _

  abstract
    null : T.∥ Null ∥₁
    null = Iso.fun ST.PathIdTrunc₀Iso (ν·η 1)

    composite : (x : π' 18 (S₊∙ 10)) → fst q₊ (fst i₊ x) ≡ 1π' 18
    composite = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      pointed (isConnectedSubtr 3 10 (sphereConnected 12)) (M.q ∘∙ (i ∘∙ f))
        (const∙ _ _) (funExt λ _ → sym (merid (pt (S₊∙ 11))))

  module Extension (p : Null) where
    D = A.specified-extension (ν 2) p
    test = π'∘∙Hom 17 D

    abstract
      restrict : (x : π' 18 (S₊∙ 10)) → fst test (fst i₊ x) ≡ fst post x
      restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (sym (∘∙-assoc D i f) ∙ cong (_∘∙ f) (A.specified-extension-codomain (ν 2) p))

      through : (x : π' 15 M.Cη₁₀) →
        fst test (ST.map (_∘∙ M.ν₁₅) x) ≡ fst pre (fst (π'∘∙Hom 14 D) x)
      through = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (sym (∘∙-assoc D v M.ν₁₅))

      vanish : fst test Cone.double ≡ 1π' 18
      vanish = homPresℤ· test Cone.Vν (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 17 (S₊∙ 7) ]·_) (through Cone.V)
        ∙ sym (homPresℤ· pre (fst (π'∘∙Hom 14 D) Cone.V) (pos 2))
        ∙ cong (fst pre) (SevenAlgebra.source _) ∙ pres1 (snd pre)

      closed : (x : π' 18 (S₊∙ 10)) → fst post x ≡ 1π' 18
      closed x = sym (restrict x) ∙ Sum.rec
        (λ h → cong (fst test) h ∙ pres1 (snd test))
        (λ h → cong (fst test) h ∙ vanish)
        (cone (fst i₊ x) (composite x))

abstract
  seven : (x : π' 18 (S₊∙ 10)) → fst post x ≡ 1π' 18
  seven x = T.rec (ST.squash₂ _ _) (λ p → Extension.closed p x) null

  three : (v : π' 15 (S₊∙ 7)) → fst (iterate 14 3 3) (fst (π'∘∙Hom 14 q) v) ≡ 1π' 18
  three v = Post.natural 14 6 3 q 3 v ∙ seven (fst (iterate 14 6 3) v)

  killed : (v : π' 15 (S₊∙ 7)) → fst (iterate 14 3 9) (fst (π'∘∙Hom 14 q) v) ≡ 1π' 24
  killed v = cong (fst (iterate 17 6 6)) (three v) ∙ pres1 (snd (iterate 17 6 6))
