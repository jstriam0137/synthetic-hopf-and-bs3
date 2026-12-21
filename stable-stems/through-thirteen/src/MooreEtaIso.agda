{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaIso where

-- Extension of η identifies the eighth Moore stem with the whole
-- ninth sphere stem. The bottom includes the decomposable plane.
-- The other fibre is sent to the four values of ⟨η,2,120σ⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; GroupEquiv→GroupHom; compGroupHom; BijectionIsoToGroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (from-base)
open SpectrumCharts.Products using (image)
open import SpectrumPairings using (read; read-class)
open import NineSpectrum using (module EtaLeft; η; commute)
open import NineSpectrumCone using (test; at-nine; at-cone; multiply)
open import MuReadout using (W; μ-bar; backward)
open import NinthStemCandidate using (module Bracket)
open import MooreEta
import LowProducts as P
import NineDecomposables as F
import MooreToda as T₉
open IsGroupHom

sphere : GroupEquiv F.X D
sphere = compGroupEquiv (read 8 1 1) (Stem.step 8 1)
entry = compGroupHom (GroupEquiv→GroupHom sphere) include
result = compGroupHom eta (GroupEquiv→GroupHom (from-base 9 0))

private
  module A = GroupStr (snd H)
  module B = GroupStr (snd N)
  module U = GroupStr (snd F.Y)
  module V = GroupStr (snd W)
  j = fst (from-base 9 0)
  t = fst sphere

  abstract
    post-η : (y : fst F.X) → image 9 0 (fst post (fst t y)) ≡ fst multiply y
    post-η y = sym (proof y (fst (fst (read 8 1 1)) y) refl) ∙ commute y
      where
      proof : (z : fst F.X) (x : fst (Stem.G 8 1)) → fst (fst (read 8 1 1)) z ≡ x →
        EtaLeft.product η z ≡ image 9 0 (fst post (fst (fst (Stem.step 8 1)) x))
      proof z = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → U.is-set _ _ _ _))
        (λ f p → EtaLeft.evaluate η z (P.η 8) f (read-class 1 8 8 (P.η 0)) p)

abstract
  on-entry : (x : fst F.X) → fst result (fst entry x) ≡ fst multiply x
  on-entry x = cong (fst j) (on-bottom (fst t x)) ∙ post-η x

  faithful : isMono entry
  faithful {x} {y} e = F.injective {x} {y}
    (sym (on-entry x) ∙ cong (fst result) e ∙ on-entry y)

  included : isMono include
  included {x} {y} e = sym (secEq t x)
    ∙ cong (fst t) (faithful {invEq t x} {invEq t y}
      (cong (fst include) (secEq t x) ∙ e ∙ cong (fst include) (sym (secEq t y))))
    ∙ secEq t y

  kernel : (x : fst H) → isInKer top x → isInIm entry x
  kernel x p = T.map (λ { (v , e) → invEq t v , cong (fst include) (secEq t v) ∙ e })
    (exact x p)

  marked : (x : fst H) → fst top x ≡ mark → fst test (fst result x) ≡ μ-bar
  marked x p = T.rec (V.is-set _ _) (λ a → cong (λ z → fst test (fst j z)) (computes-on a x)
    ∙ T₉.Readout.on-mark a x p) first

  member : (x : fst H) → fst top x ≡ mark → Bracket.Member (fst eta x)
  member x p = transport (sym (T₉.membership _)) (backward _ (marked x p))

  realize : (x : fst N) → Bracket.Member x →
    T.∥ Σ[ v ∈ fst H ] (Σ[ _ ∈ fst top v ≡ mark ] fst eta v ≡ x) ∥₁
  realize x = T.map λ { ((p , q) , e) → ∣ C.coextension q ∣₂ , projects q , on-lift p q ∙ e }

private
  abstract
    mono : isInjective eta
    mono x p = Sum.rec below higher (alternatives x)
      where
      below : isInKer top x → x ≡ A.1g
      below t₀ = T.rec (A.is-set _ _) (λ { (w , e) →
        sym e ∙ cong (fst entry) (F.injective {w} {GroupStr.1g (snd F.X)}
          (sym (on-entry w) ∙ cong (fst result) e ∙ cong (fst j) p
           ∙ pres1 (snd (from-base 9 0)) ∙ sym (pres1 (snd multiply))))
          ∙ pres1 (snd entry) }) (kernel x t₀)
      higher : fst top x ≡ mark → x ≡ A.1g
      higher t₀ = Empty.rec (T₉.nonzero (sym (marked x t₀)
        ∙ cong (fst test) (cong (fst j) p ∙ pres1 (snd (from-base 9 0))) ∙ pres1 (snd test)))

    onto : isSurjective eta
    onto x = Sum.rec below higher (F.alternatives (fst test (fst j x))
      (im∈ker (at-cone _) T.∣ fst j x , refl ∣₁))
      where
      below : isInKer test (fst j x) → isInIm eta x
      below p = T.map (λ { (w , e) → fst entry w ,
        sym (retEq j (fst eta (fst entry w))) ∙ cong (invEq j) (on-entry w ∙ e) ∙ retEq j x })
        (ker∈im (at-nine _) p)
      higher : fst test (fst j x) ≡ F.generator → isInIm eta x
      higher p = T.map (λ { (v , _ , e) → v , e }) (realize x
        (transport (sym (T₉.membership x)) (backward _ (p ∙ sym T₉.canonical))))

equivalence : GroupEquiv H N
equivalence = BijectionIsoToGroupEquiv (bijIso eta mono onto)
