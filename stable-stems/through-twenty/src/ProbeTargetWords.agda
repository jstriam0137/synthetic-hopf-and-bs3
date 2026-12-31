{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeTargetWords where

-- The integral input is reduced before reading the Steenrod basis.
-- Words ending in Sq¹ vanish, leaving at most three columns.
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
open import AdamsTerms using (H)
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

private module B = Window 63 0
private module K₅ = Window 54 5 using (module Basis; on-point; point; u)
private module K₈ = Window 54 8 using (module Basis; on-point; point; u)
private module K₉ = Window 54 9 using (module Basis; on-point; point; u)

hh = ∣ h ∣₂
s₅ = SqRed⁺ 55 5 hh
s₆₂ = SqRed⁺ 57 6 (SqRed⁺ 55 2 hh)
s₈ = SqRed⁺ 55 8 hh
s₆₃ = SqRed⁺ 58 6 (SqRed⁺ 55 3 hh)
s₇₂ = SqRed⁺ 57 7 (SqRed⁺ 55 2 hh)
s₉ = SqRed⁺ 55 9 hh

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
  module N = Window n k
  private
    d = suc (n + k)
    J = Sub.pull P (coHomHom∙ d f)
  abstract
    all : N.Basis.Generate → Coef.All (λ w → has J (N.point w)) (Coef.pool k) →
      (x : fst (H (K (suc n)) (suc (n + k)))) → has P (coHomFun∙ (suc (n + k)) f x)
    all gen = N.all gen (has J) (prop J) (base J) (add J)

import Cubical.Homotopy.Connected

module Test60 (P : Subspace (H target 60)) where
  module D = Degree 60 (48 , refl)
  module E = D.Test (has P) (prop P) (add P)
  module J = L 54 5 h P
  abstract
    conclude : D.Reduction → K₅.Basis.Generate → has P s₅ →
      (x : fst (H target 60)) → has P x
    conclude red gen p5 = E.all red
      (J.all gen (k41 , k5 , tt)) (above g) (above t)
      where
      above : (i : target →∙ K 64) → (x : fst (H (K 64) 60)) → has P (coHomFun∙ 60 i x)
      above i x = subst (has P) (sym (cong (coHomFun∙ 60 i) (low 60 (3 , refl) x)
        ∙ pres1 (snd (coHomHom∙ 60 i)))) (base P)
      k41 : has P (coHomFun∙ 60 h (K₅.point (4 ∷ 1 ∷ [])))
      k41 = subst (has P) (sym (cong (coHomFun∙ 60 h) (sym (K₅.on-point (4 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 56 4 h (SqRed⁺ 55 1 K₅.u) ∙ cong (SqRed⁺ 56 4) (SqRed⁺-natural 55 1 h K₅.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h)))
        ∙ cong (SqRed⁺ 56 4) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 4)))) (base P)
      k5 : has P (coHomFun∙ 60 h (K₅.point (5 ∷ [])))
      k5 = subst (has P) (sym (cong (coHomFun∙ 60 h) (sym (K₅.on-point (5 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 55 5 h K₅.u ∙ cong (SqRed⁺ 55 5) (cong ∣_∣₂ (∘∙-idʳ h)))) p5

module Test63 (P : Subspace (H target 63)) where
  module D = Degree 63 (45 , refl)
  module E = D.Test (has P) (prop P) (add P)
  module J = L 54 8 h P
  abstract
    conclude : D.Reduction → K₈.Basis.Generate → has P s₆₂ → has P s₈ →
      (x : fst (H target 63)) → has P x
    conclude red gen p62 p8 = E.all red
      (J.all gen (k521 , k62 , k71 , k8 , tt)) (above g) (above t)
      where
      above : (i : target →∙ K 64) → (x : fst (H (K 64) 63)) → has P (coHomFun∙ 63 i x)
      above i x = subst (has P) (sym (cong (coHomFun∙ 63 i) (low 63 (0 , refl) x)
        ∙ pres1 (snd (coHomHom∙ 63 i)))) (base P)
      k521 : has P (coHomFun∙ 63 h (K₈.point (5 ∷ 2 ∷ 1 ∷ [])))
      k521 = subst (has P) (sym (cong (coHomFun∙ 63 h) (sym (K₈.on-point (5 ∷ 2 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 58 5 h (SqRed⁺ 56 2 (SqRed⁺ 55 1 K₈.u)) ∙ cong (SqRed⁺ 58 5) (SqRed⁺-natural 56 2 h (SqRed⁺ 55 1 K₈.u) ∙ cong (SqRed⁺ 56 2) (SqRed⁺-natural 55 1 h K₈.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h))))
        ∙ cong (SqRed⁺ 58 5) (cong (SqRed⁺ 56 2) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 2))) ∙ pres1 (snd (SqRed⁺Hom {A = target} 58 5)))) (base P)
      k62 : has P (coHomFun∙ 63 h (K₈.point (6 ∷ 2 ∷ [])))
      k62 = subst (has P) (sym (cong (coHomFun∙ 63 h) (sym (K₈.on-point (6 ∷ 2 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 57 6 h (SqRed⁺ 55 2 K₈.u) ∙ cong (SqRed⁺ 57 6) (SqRed⁺-natural 55 2 h K₈.u ∙ cong (SqRed⁺ 55 2) (cong ∣_∣₂ (∘∙-idʳ h))))) p62
      k71 : has P (coHomFun∙ 63 h (K₈.point (7 ∷ 1 ∷ [])))
      k71 = subst (has P) (sym (cong (coHomFun∙ 63 h) (sym (K₈.on-point (7 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 56 7 h (SqRed⁺ 55 1 K₈.u) ∙ cong (SqRed⁺ 56 7) (SqRed⁺-natural 55 1 h K₈.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h)))
        ∙ cong (SqRed⁺ 56 7) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 7)))) (base P)
      k8 : has P (coHomFun∙ 63 h (K₈.point (8 ∷ [])))
      k8 = subst (has P) (sym (cong (coHomFun∙ 63 h) (sym (K₈.on-point (8 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 55 8 h K₈.u ∙ cong (SqRed⁺ 55 8) (cong ∣_∣₂ (∘∙-idʳ h)))) p8

module Test64 (P : Subspace (H target 64)) where
  module D = Degree 64 (44 , refl)
  module E = D.Test (has P) (prop P) (add P)
  module J = L 54 9 h P
  abstract
    conclude : D.Reduction → K₉.Basis.Generate → B.Basis.Generate →
      has P s₆₃ → has P s₇₂ → has P s₉ →
      has P ∣ g ∣₂ → has P ∣ t ∣₂ → (x : fst (H target 64)) → has P x
    conclude red gen high p63 p72 p9 a b = E.all red
      (J.all gen (k621 , k63 , k72 , k81 , k9 , tt)) (above g a) (above t b)
      where
      above : (i : target →∙ K 64) → has P ∣ i ∣₂ →
        (x : fst (H (K 64) 64)) → has P (coHomFun∙ 64 i x)
      above i u = L.all 63 0 i P high
        (subst (has P) (cong ∣_∣₂ (sym (∘∙-idʳ i)) ∙ cong (coHomFun∙ 64 i) (sym (substRefl {B = λ d → fst (H (K 64) d)} B.u) ∙ B.on-point [] refl)) u , tt)
      k621 : has P (coHomFun∙ 64 h (K₉.point (6 ∷ 2 ∷ 1 ∷ [])))
      k621 = subst (has P) (sym (cong (coHomFun∙ 64 h) (sym (K₉.on-point (6 ∷ 2 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 58 6 h (SqRed⁺ 56 2 (SqRed⁺ 55 1 K₉.u)) ∙ cong (SqRed⁺ 58 6) (SqRed⁺-natural 56 2 h (SqRed⁺ 55 1 K₉.u) ∙ cong (SqRed⁺ 56 2) (SqRed⁺-natural 55 1 h K₉.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h))))
        ∙ cong (SqRed⁺ 58 6) (cong (SqRed⁺ 56 2) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 2))) ∙ pres1 (snd (SqRed⁺Hom {A = target} 58 6)))) (base P)
      k63 : has P (coHomFun∙ 64 h (K₉.point (6 ∷ 3 ∷ [])))
      k63 = subst (has P) (sym (cong (coHomFun∙ 64 h) (sym (K₉.on-point (6 ∷ 3 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 58 6 h (SqRed⁺ 55 3 K₉.u) ∙ cong (SqRed⁺ 58 6) (SqRed⁺-natural 55 3 h K₉.u ∙ cong (SqRed⁺ 55 3) (cong ∣_∣₂ (∘∙-idʳ h))))) p63
      k72 : has P (coHomFun∙ 64 h (K₉.point (7 ∷ 2 ∷ [])))
      k72 = subst (has P) (sym (cong (coHomFun∙ 64 h) (sym (K₉.on-point (7 ∷ 2 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 57 7 h (SqRed⁺ 55 2 K₉.u) ∙ cong (SqRed⁺ 57 7) (SqRed⁺-natural 55 2 h K₉.u ∙ cong (SqRed⁺ 55 2) (cong ∣_∣₂ (∘∙-idʳ h))))) p72
      k81 : has P (coHomFun∙ 64 h (K₉.point (8 ∷ 1 ∷ [])))
      k81 = subst (has P) (sym (cong (coHomFun∙ 64 h) (sym (K₉.on-point (8 ∷ 1 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 56 8 h (SqRed⁺ 55 1 K₉.u) ∙ cong (SqRed⁺ 56 8) (SqRed⁺-natural 55 1 h K₉.u ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ h)))
        ∙ cong (SqRed⁺ 56 8) (vanishes) ∙ pres1 (snd (SqRed⁺Hom {A = target} 56 8)))) (base P)
      k9 : has P (coHomFun∙ 64 h (K₉.point (9 ∷ [])))
      k9 = subst (has P) (sym (cong (coHomFun∙ 64 h) (sym (K₉.on-point (9 ∷ []) refl) ∙ substRefl {B = λ d → fst (H (K 55) d)} _)
        ∙ SqRed⁺-natural 55 9 h K₉.u ∙ cong (SqRed⁺ 55 9) (cong ∣_∣₂ (∘∙-idʳ h)))) p9
