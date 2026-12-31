{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMiddleSpan where

-- The degree-55 integral equation supplies two independent
-- Steenrod words in each of degrees 61 and 62.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import ProbeTargetCover
open import TowerProbeEquations using (target; module I)
open import BinarySubspace as Sub using (Subspace; has; base; add; prop)
open import SteenrodCoefficient as Coef using (module Window)
import Cubical.Homotopy.Connected
import HopfInvariantOne.Geometry.FiniteEMConnectivity
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)

module B = Window 63 0
import SingleEMBasis
import StableReduction as R
private module K₆ = Window 54 6 using (module Basis; on-point; point; u)
private module K₇ = Window 54 7 using (module Basis; on-point; point; u)

hh = ∣ h ∣₂
s₄₂ = SqRed⁺ 57 4 (SqRed⁺ 55 2 hh)
s₆ = SqRed⁺ 55 6 hh
s₅₂ = SqRed⁺ 57 5 (SqRed⁺ 55 2 hh)
s₇ = SqRed⁺ 55 7 hh

private
  abstract
    vanishes : SqRed⁺ 55 1 hh ≡ 0ₕ∙ 56
    vanishes = cong ∣_∣₂ (sym (∘∙-assoc (HopfInvariantOne.Geometry.SteenrodConnecting.Sq⁺∙ 55 1) I.s l))
      ∙ cong (coHomFun∙ 56 l) (I.gap (HopfInvariantOne.Geometry.SteenrodConnecting.Sq⁺∙ 55 1 ∘∙ I.s)) ∙ pres1 (snd (coHomHom∙ 56 l))

    low : (d : ℕ) → 2 + d ≤ 65 → (x : fst (H (K 64) d)) → x ≡ 0ₕ∙ d
    low d (m , p) = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ y →
        cong (Tr.rec (hLevelEM ℤ/2 d) (fst f)) (isContr→isProp c Tr.∣ y ∣ₕ Tr.∣ pt (K 64) ∣ₕ)
          ∙ snd f))
      where
      c : Cubical.Homotopy.Connected.isConnected (2 + d) (typ (K 64))
      c = HopfInvariantOne.Geometry.FiniteEMConnectivity.connected-type-≤ (2 + d) 65 (m , p)
        (isConnectedEM 64)

module L (n k : ℕ) (f : target →∙ K (suc n)) (P : Subspace (H target (suc (n + k)))) where
  private module N = Window n k using (module Basis; all; point)
  private
    d = suc (n + k)
    J = Sub.pull P (coHomHom∙ d f)
  abstract
    all : N.Basis.Generate → Coef.All (λ w → has J (N.point w)) (Coef.pool k) →
      (x : fst (H (K (suc n)) (suc (n + k)))) → has P (coHomFun∙ (suc (n + k)) f x)
    all gen = N.all gen (has J) (prop J) (base J) (add J)

import Cubical.Homotopy.Connected

module Test61 (P : Subspace (H target 61)) where
  module D = Degree 61 (47 , refl)
  private module E = D.Test (has P) (prop P) (add P) using (all)
  private module J = L 54 6 h P
  abstract
    conclude : D.Reduction → K₆.Basis.Generate → has P s₄₂ → has P s₆ →
      (x : fst (H target 61)) → has P x
    conclude red gen p42 p6 = E.all red
      (J.all gen (k42 , k51 , k6 , tt)) (above g) (above t)
      where
      above : (i : target →∙ K 64) → (x : fst (H (K 64) 61)) → has P (coHomFun∙ 61 i x)
      above i x = subst (has P) (sym (cong (coHomFun∙ 61 i) (low 61 (2 , refl) x)
        ∙ pres1 (snd (coHomHom∙ 61 i)))) (base P)
      k42 : has P (coHomFun∙ 61 h (K₆.point (4 ∷ 2 ∷ [])))
      k42 = subst (has P) (sym (cong (coHomFun∙ 61 h) (sym (K₆.on-point (4 ∷ 2 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 57 4 h (SqRed⁺ 55 2 K₆.u) ∙ cong (SqRed⁺ 57 4) (SqRed⁺-natural 55 2 h K₆.u ∙ cong (SqRed⁺ 55 2) (cong ∣_∣₂ (∘∙-idʳ h))))) p42
      k51 : has P (coHomFun∙ 61 h (K₆.point (5 ∷ 1 ∷ [])))
      k51 = subst (has P) (sym (cong (coHomFun∙ 61 h) (sym (K₆.on-point (5 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 56 5 h (SqRed⁺ 55 1 K₆.u) ∙ cong (SqRed⁺ 56 5) (SqRed⁺-natural 55 1 h K₆.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h)))
        ∙ cong (SqRed⁺ 56 5) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 5)))) (base P)
      k6 : has P (coHomFun∙ 61 h (K₆.point (6 ∷ [])))
      k6 = subst (has P) (sym (cong (coHomFun∙ 61 h) (sym (K₆.on-point (6 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 55 6 h K₆.u ∙ cong (SqRed⁺ 55 6) (cong ∣_∣₂ (∘∙-idʳ h)))) p6

module Test62 (P : Subspace (H target 62)) where
  module D = Degree 62 (46 , refl)
  private module E = D.Test (has P) (prop P) (add P) using (all)
  private module J = L 54 7 h P
  abstract
    conclude : D.Reduction → K₇.Basis.Generate → has P s₅₂ → has P s₇ →
      (x : fst (H target 62)) → has P x
    conclude red gen p52 p7 = E.all red
      (J.all gen (k421 , k52 , k61 , k7 , tt)) (above g) (above t)
      where
      above : (i : target →∙ K 64) → (x : fst (H (K 64) 62)) → has P (coHomFun∙ 62 i x)
      above i x = subst (has P) (sym (cong (coHomFun∙ 62 i) (low 62 (1 , refl) x)
        ∙ pres1 (snd (coHomHom∙ 62 i)))) (base P)
      k421 : has P (coHomFun∙ 62 h (K₇.point (4 ∷ 2 ∷ 1 ∷ [])))
      k421 = subst (has P) (sym (cong (coHomFun∙ 62 h) (sym (K₇.on-point (4 ∷ 2 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 58 4 h (SqRed⁺ 56 2 (SqRed⁺ 55 1 K₇.u)) ∙ cong (SqRed⁺ 58 4) (SqRed⁺-natural 56 2 h (SqRed⁺ 55 1 K₇.u) ∙ cong (SqRed⁺ 56 2) (SqRed⁺-natural 55 1 h K₇.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h))))
        ∙ cong (SqRed⁺ 58 4) (cong (SqRed⁺ 56 2) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 2))) ∙ pres1 (snd (SqRed⁺Hom {A = target} 58 4)))) (base P)
      k52 : has P (coHomFun∙ 62 h (K₇.point (5 ∷ 2 ∷ [])))
      k52 = subst (has P) (sym (cong (coHomFun∙ 62 h) (sym (K₇.on-point (5 ∷ 2 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 57 5 h (SqRed⁺ 55 2 K₇.u) ∙ cong (SqRed⁺ 57 5) (SqRed⁺-natural 55 2 h K₇.u ∙ cong (SqRed⁺ 55 2) (cong ∣_∣₂ (∘∙-idʳ h))))) p52
      k61 : has P (coHomFun∙ 62 h (K₇.point (6 ∷ 1 ∷ [])))
      k61 = subst (has P) (sym (cong (coHomFun∙ 62 h) (sym (K₇.on-point (6 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 56 6 h (SqRed⁺ 55 1 K₇.u) ∙ cong (SqRed⁺ 56 6) (SqRed⁺-natural 55 1 h K₇.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h)))
        ∙ cong (SqRed⁺ 56 6) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 6)))) (base P)
      k7 : has P (coHomFun∙ 62 h (K₇.point (7 ∷ [])))
      k7 = subst (has P) (sym (cong (coHomFun∙ 62 h) (sym (K₇.on-point (7 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 55 7 h K₇.u ∙ cong (SqRed⁺ 55 7) (cong ∣_∣₂ (∘∙-idʳ h)))) p7

abstract
  span61 : (P : Subspace (H target 61)) → has P s₄₂ → has P s₆ → (x : fst (H target 61)) → has P x
  span61 P = Test61.conclude P (R.At.generates 53 61 (46 , refl) (46 , refl))
    (SingleEMBasis.Window.generate 54 6 (48 , refl))

  span62 : (P : Subspace (H target 62)) → has P s₅₂ → has P s₇ → (x : fst (H target 62)) → has P x
  span62 P = Test62.conclude P (R.At.generates 53 62 (45 , refl) (45 , refl))
    (SingleEMBasis.Window.generate 54 7 (47 , refl))
