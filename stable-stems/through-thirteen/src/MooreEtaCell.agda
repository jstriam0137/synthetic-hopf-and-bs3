{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaCell where

-- Kill iση by attaching a single cell to the Moore space along iη.
-- In π₂₀, excision identifies the complete kernel with that line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedClasses using (pointed)
open import SuspensionComposition using (raise; iterate; module Post)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (from-base)
open import StableStems.SeventhRange using (projection)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import NinthStemCandidate using (middle)
open import ConeMarked using (η₁₀)
open import EighthStem using (ση; twice-ση)
open import MooreEta using (M; H; G; include; module C)
open import MooreDetector using (put; iση)
import EtaSigma
import ConeTestEta
import FibreConeExcision as Ex
open IsGroupHom

i = C.Middle.quotient
η₁₂ = raise 10 9 2 η₁₀
attaching : S₊∙ 13 →∙ M
attaching = i ∘∙ η₁₂
column = π'∘∙Hom 19 attaching

private
  module A = GroupStr (snd H)
  e : GroupEquiv (ℤGroup/ 240) G
  e = compGroupEquiv (seventh-stem 2) (compGroupEquiv (Stem.step 7 2) (Stem.step 7 3))
  gen = fst (fst e) (1 , tt)

  cM : isConnected 13 (typ M)
  cM = isConnectedCofib 11 {f = fst middle}
    (isConnectedFunCancel' (fst middle) (λ _ → tt) 12
      (isConnected→isConnectedFun _ (sphereConnected 12))
      (isConnected→isConnectedFun _ (isConnectedSubtr 12 1 (sphereConnected 12))))
  c : isConnectedFun 9 (fst attaching)
  c = isConnectedFunCancel' (fst attaching) (λ _ → tt) 9
    (isConnected→isConnectedFun _ (isConnectedSubtr 10 3 cM))
    (isConnected→isConnectedFun _ (isConnectedSubtr 9 5 (sphereConnected 13)))
  module E = Ex.Attachment 19 13 8 refl (sphereConnected 13) attaching c

  abstract
    combine : (x : fst G) → fst column x ≡ fst include (fst (π'∘∙Hom 19 η₁₂) x)
    combine = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (∘∙-assoc i η₁₂ g)

    image : fst column gen ≡ iση
    image = combine gen ∙ cong (fst include)
      (cong (fst (π'∘∙Hom 19 η₁₂)) (cong (fst (iterate 17 10 2)) (seventh-stem-at-one 2))
         ∙ sym (Post.natural 17 10 9 η₁₀ 2 ∣ projection 2 ∣₂)
         ∙ cong (fst (iterate 17 9 2)) (EtaSigma.commute ∙ sym (retEq (fst (from-base 8 1)) ση)))

    order : pos 2 ℤ[ H ]· iση ≡ A.1g
    order = sym (homPresℤ· put ση (pos 2)) ∙ cong (fst put) twice-ση ∙ pres1 (snd put)

  module Parity = ConeTestEta.Parity e column iση image order

Y = E.Y
inc = E.j
Target = π'Gr 19 Y
forget = π'∘∙Hom 19 inc

abstract
  connected : isConnected 3 (typ Y)
  connected = isConnectedSubtr 3 7 (isConnectedCofib 8 {f = fst attaching} c)

  composite : (x : fst G) → isInKer forget (fst column x)
  composite = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    pointed connected _ _ (funExt λ z → sym (P.push (fst g z)))

  kills : isInKer forget iση
  kills = cong (fst forget) (sym image) ∙ composite gen

  kernel : (x : fst H) → isInKer forget x → T.∥ (x ≡ A.1g) ⊎ (x ≡ iση) ∥₁
  kernel x h = T.map (λ { (v , p) → subst Parity.Either p (Parity.cases v) }) (E.kernel x h)
