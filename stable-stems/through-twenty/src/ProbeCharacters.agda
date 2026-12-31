{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeCharacters where

-- Pair the suspended real and complex test cycles on the fibre.
-- Work with components of maps, so no representative is chosen
-- for the integral nullhomotopy in the complex test.

open import Cubical.Foundations.Pointed

private module ProbeComplexSection where
  -- The first coordinate has a fixed instability track. For the
  -- integral coordinate all choices lie in one component, as the
  -- suspended projective pair has no integral class in degree 62.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
  open import Cubical.Homotopy.Connected using (isConnectedPath)
  open import Cubical.Foundations.HLevels using (isOfHLevelPath')
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
  open import TowerProbeFibres
  open import SuspendedProjectiveClass using (K)
  open import TowerProbeBase using (P; B; a; value; u)
  import ProbeSuspensionTracks
  import ProjectiveOverlap
  open import TowerProbeLines using (gap62)

  module Given (X : Pointed₀) (w : X →∙ K 51) (left : q ∘∙ w ≡ const∙ _ _) where
    private
      both : r ∘∙ w ≡ const∙ _ _ → f ∘∙ w ≡ const∙ _ _
      both right = constantPointed≡ (f ∘∙ w) (λ i y → fst (left i) y , fst (right i) y)
    lift : r ∘∙ w ≡ const∙ _ _ → X →∙ V′
    lift e = Lift.PointedLift.pointed-lift f w (both e)
    commutes : (e : r ∘∙ w ≡ const∙ _ _) → j ∘∙ lift e ≡ w
    commutes e = Lift.PointedLift.lift-square f w (both e)

  module S = ProbeSuspensionTracks.At B 8 u using (first; value; w)
  private
    abstract
      w : P →∙ K 51
      w = S.w 43
      identity : ∣ w ∣₂ ≡ ∣ a ∣₂
      identity = S.value 43 ∙ sym value
      null : fst (q ∘∙ w) ≡ fst (const∙ P (K 62))
      null = cong fst (S.first 43 (0 , refl))
    left : q ∘∙ w ≡ const∙ _ _
    left = constantPointed≡ (q ∘∙ w) null
    module E = Given P w left using (commutes; lift)

    abstract
      right : T.∥ r ∘∙ w ≡ const∙ _ _ ∥₁
      right = T.map (λ (e : t ∘∙ w ≡ const∙ _ _) → constantPointed≡ (r ∘∙ w) ((λ i y → fst β.β (fst (e i) y)) ∙ (λ i y → snd β.β i))
        ) (Iso.fun ST.PathIdTrunc₀Iso (gap62 ∣ t ∘∙ w ∣₂))

      loops : (d : const∙ P I.Z ≡ const∙ P I.Z) → T.∥ d ≡ refl ∥₁
      loops d = T.map (cong (Iso.inv (ΩfunExtIso P I.Z)))
        (ProjectiveOverlap.clear 43 9 (Ω I.Z)
          (isConnectedPath 63 (isConnectedKn 62) _ _)
          (isOfHLevelPath' 64 (Tr.isOfHLevelTrunc _) _ _)
          (Iso.fun (ΩfunExtIso P I.Z) d))

      same : {z : P →∙ I.Z} (p d : z ≡ const∙ P I.Z) → T.∥ p ≡ d ∥₁
      same {z} p d = J (λ u _ → (e : u ≡ const∙ P I.Z) →
        (g : u ≡ const∙ P I.Z) → T.∥ e ≡ g ∥₁)
        (λ e g → T.rec T.squash₁ (λ a → T.map (λ b → a ∙ sym b) (loops g)) (loops e))
        (sym p) p d

      base : T.∥ r ∘∙ w ≡ const∙ _ _ ∥₁ → ST.∥ P →∙ V′ ∥₂
      base = T.rec→Set ST.squash₂ (λ e → ∣ E.lift e ∣₂)
        (λ e d → T.rec (ST.squash₂ _ _) (cong (λ b → ∣ E.lift b ∣₂)) (same e d))

      read : (z : T.∥ r ∘∙ w ≡ const∙ _ _ ∥₁) → ST.map (j ∘∙_) (base z) ≡ ∣ a ∣₂
      read = T.elim (λ _ → ST.squash₂ _ _) (λ e → cong ∣_∣₂ (E.commutes e) ∙ identity)

  abstract
    chosen : ST.∥ P →∙ V′ ∥₂
    chosen = base right

    reads : ST.map (j ∘∙_) chosen ≡ ∣ a ∣₂
    reads = read right

private module ProbeRealRead where
  -- Compare the two real projective generators after suspension.

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Bool using (true; false)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import SuspendedProjectiveClass using (K)
  import TowerProjectiveRead as Pair

  open import ProbeRealPair as M using (B; u; R; module L; module S)
  open import AdamsTerms using (H; module At)
  open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)

  prefix : (k n : ℕ) → AbGroupHom (H B n) Scalars → AbGroupHom (H (L.U k) (k + n)) Scalars
  prefix k n χ = compGroupHom (L.down k n) χ

  abstract
    evaluate : (k n : ℕ) (u : fst (H B n)) (w : Word) (χ : AbGroupHom (H B (output n w)) Scalars)
      (x : fst (H (L.U k) (k + output n w))) →
      fst (L.A.R.embed k (k + output n w)) x ≡
        L.A.R.Words.evaluate k w (fst (L.A.R.embed k (k + n)) (fst (L.up k n) u)) →
      fst (prefix k (output n w) χ) x ≡ fst χ (At.R.reduced-word B n w u)
    evaluate k n u w χ x q = cong (fst χ) (cong (fst (L.down k (output n w)))
      (L.A.R.faithful k (k + output n w) x _ (q ∙ sym (L.reads-word k n u w)))
        ∙ L.retract k (output n w) (At.R.reduced-word B n w u))

  χ : AbGroupHom (H R 63) Scalars
  χ = prefix 47 16 M.χ
  x : fst (H R 51)
  x = fst (L.up 47 4) ∣ u ∣₂

  abstract
    observe831 : fst χ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 x))) ≡ true
    observe831 = evaluate 47 4 ∣ u ∣₂ (8 ∷ 3 ∷ 1 ∷ []) M.χ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 x)))
      (L.A.R.word-agrees 47 51 (8 ∷ 3 ∷ 1 ∷ []) x)
      ∙ M.left-8-3-1

    observe84 : fst χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 x)) ≡ true
    observe84 = evaluate 47 4 ∣ u ∣₂ (8 ∷ 4 ∷ []) M.χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 x))
      (L.A.R.word-agrees 47 51 (8 ∷ 4 ∷ []) x)
      ∙ M.left-8-4

    observe921 : fst χ (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 x))) ≡ false
    observe921 = evaluate 47 4 ∣ u ∣₂ (9 ∷ 2 ∷ 1 ∷ []) M.χ (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 x)))
      (L.A.R.word-agrees 47 51 (9 ∷ 2 ∷ 1 ∷ []) x)
      ∙ M.left-9-2-1

    observe93 : fst χ (SqRed⁺ 54 9 (SqRed⁺ 51 3 x)) ≡ false
    observe93 = evaluate 47 4 ∣ u ∣₂ (9 ∷ 3 ∷ []) M.χ (SqRed⁺ 54 9 (SqRed⁺ 51 3 x))
      (L.A.R.word-agrees 47 51 (9 ∷ 3 ∷ []) x)
      ∙ M.left-9-3

    observe102 : fst χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 x)) ≡ false
    observe102 = evaluate 47 4 ∣ u ∣₂ (10 ∷ 2 ∷ []) M.χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 x))
      (L.A.R.word-agrees 47 51 (10 ∷ 2 ∷ []) x)
      ∙ M.left-10-2

    observe111 : fst χ (SqRed⁺ 52 11 (SqRed⁺ 51 1 x)) ≡ false
    observe111 = evaluate 47 4 ∣ u ∣₂ (11 ∷ 1 ∷ []) M.χ (SqRed⁺ 52 11 (SqRed⁺ 51 1 x))
      (L.A.R.word-agrees 47 51 (11 ∷ 1 ∷ []) x)
      ∙ M.left-11-1

    observe12 : fst χ (SqRed⁺ 51 12 x) ≡ false
    observe12 = evaluate 47 4 ∣ u ∣₂ (12 ∷ []) M.χ (SqRed⁺ 51 12 x)
      (L.A.R.word-agrees 47 51 (12 ∷ []) x)
      ∙ M.left-12

  open import TowerProbeFibres using (V′; f; j)
  import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
  private
    abstract
      w : R →∙ K 51
      w = S.w 47
      identity : ∣ w ∣₂ ≡ x
      identity = S.value 47
      null : fst (f ∘∙ w) ≡ fst (const∙ R TowerProbeFibres.target)
      null = λ i y → fst (S.first 47 (4 , refl) i) y , r-null i y
        where
        r-null : fst (TowerProbeFibres.r ∘∙ w) ≡ fst (const∙ R TowerProbeFibres.I.Z)
        r-null = (λ i y → fst TowerProbeFibres.β.β (fst (S.second 47 (0 , refl) i) y))
          ∙ λ i _ → snd TowerProbeFibres.β.β i
    module A = Lift.PointedLift f w (constantPointed≡ (f ∘∙ w) null)
  abstract
    chosen : R →∙ V′
    chosen = A.pointed-lift
    reads : ∣ j ∘∙ chosen ∣₂ ≡ x
    reads = cong ∣_∣₂ A.lift-square ∙ identity

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import TowerProbeBase using (P; a)
open import TowerProbeFibres using (V′; j)
open import ProbeRealPair using (R)
module A = ProbeRealRead
private module E = ProbeComplexSection using (chosen; reads)
import TowerProbeLines as B
open IsGroupHom using (pres1)
private module S = AbGroupStr (snd Scalars)

pull : {X Y : Pointed₀} (n : ℕ) → ∥ X →∙ Y ∥₂ → AbGroupHom (H Y n) (H X n)
pull {X} {Y} n = ST.rec (isSetGroupHom {G = AbGroup→Group (H Y n)} {H = AbGroup→Group (H X n)})
  (coHomHom∙ n)

abstract
  compose : {X Y Z : Pointed₀} (n : ℕ) (g : Y →∙ Z)
    (u : ∥ X →∙ Y ∥₂) (z : fst (H Z n)) →
    fst (pull n u) (coHomFun∙ n g z) ≡ fst (pull n (ST.map (g ∘∙_) u)) z
  compose n g = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _)))
    λ k → ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (∘∙-assoc v g k)

  square : {X Y : Pointed₀} (n i : ℕ) (u : ∥ X →∙ Y ∥₂) (z : fst (H Y n)) →
    fst (pull (n Cubical.Data.Nat.+ i) u) (SqRed⁺ n i z) ≡ SqRed⁺ n i (fst (pull n u) z)
  square n i = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _)))
    (SqRed⁺-natural n i)

  line : {X : Pointed₀} (u : fst (H X 51)) → fst (pull 51 u) ∣ idfun∙ (K 51) ∣₂ ≡ u
  line = ST.elim (λ _ → ST.isSetPathImplicit) λ x → cong ∣_∣₂ (∘∙-idʳ x)

χ : AbGroupHom (H V′ 63) Scalars
χ = addGroupHom (H V′ 63) Scalars (compGroupHom (pull 63 ∣ A.chosen ∣₂) A.χ)
  (compGroupHom (pull 63 E.chosen) B.χ)

u = ∣ idfun∙ (K 51) ∣₂
λ′ : AbGroupHom (H (K 51) 63) Scalars
λ′ = compGroupHom (coHomHom∙ 63 j) χ

abstract
  read : (z : fst (H (K 51) 63)) →
    fst λ′ z ≡ fst A.χ (fst (pull 63 A.x) z) S.+ fst B.χ (fst (pull 63 ∣ a ∣₂) z)
  read z = cong₂ S._+_
    (cong (fst A.χ) (compose 63 j ∣ A.chosen ∣₂ z ∙ cong (λ u → fst (pull 63 u) z) A.reads))
    (cong (fst B.χ) (compose 63 j E.chosen z ∙ cong (λ u → fst (pull 63 u) z) E.reads))

  pull831 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 y)))
  pull831 y = square 55 8 y (SqRed⁺ 52 3 (SqRed⁺ 51 1 u)) ∙ cong (SqRed⁺ 55 8) (square 52 3 y (SqRed⁺ 51 1 u) ∙ cong (SqRed⁺ 52 3) (square 51 1 y u ∙ cong (SqRed⁺ 51 1) (line y)))

  value831 : fst λ′ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true
  value831 = read (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull831 A.x) ∙ A.observe831)
    (cong (fst B.χ) (pull831 ∣ a ∣₂) ∙ (cong (fst B.χ) (cong (SqRed⁺ 55 8) (cong (SqRed⁺ 52 3) (B.gap52 (SqRed⁺ 51 1 ∣ a ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 52 3))) ∙ pres1 (snd (SqRed⁺Hom {A = P} 55 8))) ∙ pres1 (snd B.χ)))

  pull84 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 55 8 (SqRed⁺ 51 4 u)) ≡ (SqRed⁺ 55 8 (SqRed⁺ 51 4 y))
  pull84 y = square 55 8 y (SqRed⁺ 51 4 u) ∙ cong (SqRed⁺ 55 8) (square 51 4 y u ∙ cong (SqRed⁺ 51 4) (line y))

  value84 : fst λ′ (SqRed⁺ 55 8 (SqRed⁺ 51 4 u)) ≡ false
  value84 = read (SqRed⁺ 55 8 (SqRed⁺ 51 4 u)) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull84 A.x) ∙ A.observe84)
    (cong (fst B.χ) (pull84 ∣ a ∣₂) ∙ B.observe84)

  pull921 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 y)))
  pull921 y = square 54 9 y (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)) ∙ cong (SqRed⁺ 54 9) (square 52 2 y (SqRed⁺ 51 1 u) ∙ cong (SqRed⁺ 52 2) (square 51 1 y u ∙ cong (SqRed⁺ 51 1) (line y)))

  value921 : fst λ′ (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ false
  value921 = read (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull921 A.x) ∙ A.observe921)
    (cong (fst B.χ) (pull921 ∣ a ∣₂) ∙ (cong (fst B.χ) (cong (SqRed⁺ 54 9) (cong (SqRed⁺ 52 2) (B.gap52 (SqRed⁺ 51 1 ∣ a ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 52 2))) ∙ pres1 (snd (SqRed⁺Hom {A = P} 54 9))) ∙ pres1 (snd B.χ)))

  pull93 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 54 9 (SqRed⁺ 51 3 u)) ≡ (SqRed⁺ 54 9 (SqRed⁺ 51 3 y))
  pull93 y = square 54 9 y (SqRed⁺ 51 3 u) ∙ cong (SqRed⁺ 54 9) (square 51 3 y u ∙ cong (SqRed⁺ 51 3) (line y))

  value93 : fst λ′ (SqRed⁺ 54 9 (SqRed⁺ 51 3 u)) ≡ false
  value93 = read (SqRed⁺ 54 9 (SqRed⁺ 51 3 u)) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull93 A.x) ∙ A.observe93)
    (cong (fst B.χ) (pull93 ∣ a ∣₂) ∙ (cong (fst B.χ) (cong (SqRed⁺ 54 9) (B.gap54 (SqRed⁺ 51 3 ∣ a ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 54 9))) ∙ pres1 (snd B.χ)))

  pull102 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)) ≡ (SqRed⁺ 53 10 (SqRed⁺ 51 2 y))
  pull102 y = square 53 10 y (SqRed⁺ 51 2 u) ∙ cong (SqRed⁺ 53 10) (square 51 2 y u ∙ cong (SqRed⁺ 51 2) (line y))

  value102 : fst λ′ (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)) ≡ true
  value102 = read (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull102 A.x) ∙ A.observe102)
    (cong (fst B.χ) (pull102 ∣ a ∣₂) ∙ B.observe102)

  pull111 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 52 11 (SqRed⁺ 51 1 u)) ≡ (SqRed⁺ 52 11 (SqRed⁺ 51 1 y))
  pull111 y = square 52 11 y (SqRed⁺ 51 1 u) ∙ cong (SqRed⁺ 52 11) (square 51 1 y u ∙ cong (SqRed⁺ 51 1) (line y))

  value111 : fst λ′ (SqRed⁺ 52 11 (SqRed⁺ 51 1 u)) ≡ false
  value111 = read (SqRed⁺ 52 11 (SqRed⁺ 51 1 u)) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull111 A.x) ∙ A.observe111)
    (cong (fst B.χ) (pull111 ∣ a ∣₂) ∙ (cong (fst B.χ) (cong (SqRed⁺ 52 11) (B.gap52 (SqRed⁺ 51 1 ∣ a ∣₂)) ∙ pres1 (snd (SqRed⁺Hom {A = P} 52 11))) ∙ pres1 (snd B.χ)))

  pull12 : {X : Pointed₀} (y : fst (H X 51)) → fst (pull 63 y) (SqRed⁺ 51 12 u) ≡ (SqRed⁺ 51 12 y)
  pull12 y = square 51 12 y u ∙ cong (SqRed⁺ 51 12) (line y)

  value12 : fst λ′ (SqRed⁺ 51 12 u) ≡ false
  value12 = read (SqRed⁺ 51 12 u) ∙ cong₂ S._+_
    (cong (fst A.χ) (pull12 A.x) ∙ A.observe12)
    (cong (fst B.χ) (pull12 ∣ a ∣₂) ∙ B.observe12)
