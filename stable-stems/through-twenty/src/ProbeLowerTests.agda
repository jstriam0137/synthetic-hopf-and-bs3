{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerTests where

-- Detect the three remaining differences. The degree-54 formula
-- permits the residual multiple of w on W. The first two need
-- only be compared on W′.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H)
open IsGroupHom

open import PointwiseProbeNull using (module P)
open P using (U⁺; project)
open import TowerProbe using (G)
open import ProbeWideMark using (W; to-U)
open import ProbeProjectiveRestriction using (W′; restrict)
open import ProbeR43Primary using (source)
open import ProbeLowerForms using (Reduced; recover)
open import ProbeLowerComplement using (Small; Clear)
open import FibreBinaryBoundary using (scale)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import ProbeSecondTest
import ProbeSecondParameter
import ProbeProjectiveLow
import ProbeProjectiveCoordinates as C
import ProbeR43Complement

module F (n : ℕ) = Exact.Functor ℤ/2 n
U V A : ℕ → Type
U = λ n → fst (H U⁺ n)
V = λ n → fst (H W n)
A = λ n → fst (H G n)
L : (n : ℕ) → A n → U n
R : (n : ℕ) → U n → V n
S : (n : ℕ) → A n → V n
T′ : (n : ℕ) → V n → fst (H W′ n)
L = λ n → coHomFun∙ {G = ℤ/2} n project
R = λ n → coHomFun∙ {G = ℤ/2} n to-U
S = λ n → coHomFun∙ {G = ℤ/2} n source
T′ = λ n → coHomFun∙ {G = ℤ/2} n restrict

abstract
  along : (n : ℕ) (c : A n) → R n (L n c) ≡ S n c
  along n c = F.compose n to-U project c ∙ F.homotopy n (project ∘∙ to-U) source (λ _ → refl) c

  second : (x y : V 52) (d : U 52) → x ≡ 0ₕ∙ 52 → y ≡ 0ₕ∙ 52 →
    T′ 52 y ≡ T′ 52 x +ₕ∙ T′ 52 (R 52 d) → d ≡ 0ₕ∙ 52
  second x y d p q e = ProbeSecondTest.mono d (ProbeSecondParameter.mono (R 52 d)
    (sym (cong (_+ₕ∙ T′ 52 (R 52 d)) (cong (T′ 52) p ∙ pres1 (snd (coHomHom∙ 52 restrict)))
      ∙ AbGroupStr.+IdL (snd (H W′ 52)) _) ∙ sym e ∙ cong (T′ 52) q ∙ pres1 (snd (coHomHom∙ 52 restrict))))

  third : (x y : V 53) (d : U 53) →
    T′ 53 y ≡ T′ 53 x +ₕ∙ T′ 53 (R 53 d) → y ≡ x +ₕ∙ R 53 d
  third x y d e = isInjective→isMono (coHomHom∙ 53 restrict) ProbeProjectiveLow.mono53
    {x = y} {y = x +ₕ∙ R 53 d} (e ∙ sym (pres· (snd (coHomHom∙ 53 restrict)) x (R 53 d)))

  small : (c : A 53) → SqRed⁺ 53 2 (L 53 c) ≡ 0ₕ∙ 55 → Small c
  small c e = SqRed⁺-natural 53 2 project c ∙ e

  silent : (c : A 52) (x : V 52) → S 52 c ≡ x → SqRed⁺ 52 1 x ≡ 0ₕ∙ 53 →
    SqRed⁺ 52 1 (L 52 c) ≡ 0ₕ∙ 53
  silent c x e p = sym (SqRed⁺-natural 52 1 project c)
    ∙ cong (L 53) (ProbeR43Complement.mono₁ (SqRed⁺ 52 1 c)
      (SqRed⁺-natural 52 1 source c ∙ cong (SqRed⁺ 52 1) e ∙ p))
    ∙ pres1 (snd (coHomHom∙ 53 project))

Eligible : V 52 → V 53 → V 54 → Type
Eligible x y z = (x ≡ 0ₕ∙ 52) × Reduced y z

module Compare (x y : V 53) (a b : V 54) (u : U 53) (v : U 54) (t : Bool)
  (p : Reduced x a) (q : Reduced y b) (e : SqRed⁺ 53 2 u ≡ 0ₕ∙ 55)
  (h : T′ 53 y ≡ T′ 53 x +ₕ∙ T′ 53 (R 53 u))
  (j : b ≡ a +ₕ∙ (R 54 v +ₕ∙ S 54 (scale G 54 C.w t))) where
  private
    Goal = (u ≡ 0ₕ∙ 53) × (v ≡ 0ₕ∙ 54)
    abstract
      given : (d : A 54) → Clear d → L 54 d ≡ v → (c : A 53) → L 53 c ≡ u → Goal
      given d clear dv c cu =
        (sym cu ∙ cong (L 53) (fst z) ∙ pres1 (snd (coHomHom∙ 53 project))) ,
        (sym dv ∙ cong (L 54) (snd z) ∙ pres1 (snd (coHomHom∙ 54 project)))
        where
        w : A 54
        w = scale G 54 C.w t
        r : y ≡ x +ₕ∙ S 53 c
        r = third x y u h ∙ cong (x +ₕ∙_) (cong (R 53) (sym cu) ∙ along 53 c)
        s : b ≡ a +ₕ∙ S 54 (d +ₕ∙ w)
        s = j ∙ cong (a +ₕ∙_) (cong (_+ₕ∙ S 54 w) (cong (R 54) (sym dv) ∙ along 54 d)
          ∙ sym (pres· (snd (coHomHom∙ 54 source)) d w))
        z : (c ≡ 0ₕ∙ 53) × (d ≡ 0ₕ∙ 54)
        z = recover x a p c d t (small c (cong (SqRed⁺ 53 2) cu ∙ e)) clear
          (subst2 Reduced r s q)
  abstract
    complete : (Σ[ d ∈ A 54 ] Clear d × (L 54 d ≡ v)) → (u ≡ 0ₕ∙ 53) × (v ≡ 0ₕ∙ 54)
    complete (d , clear , dv) = T.rec (λ z z′ i → squash₂ u (0ₕ∙ 53) (fst z) (fst z′) i ,
      squash₂ v (0ₕ∙ 54) (snd z) (snd z′) i)
      (λ { (c , cu) → given d clear dv c cu }) (ProbeSecondTest.cover₃ u)
