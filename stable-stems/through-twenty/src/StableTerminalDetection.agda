{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableTerminalDetection where

-- The fundamental test on the last fibre. A relation among the
-- operations on x is killed by RIGHT multiplication by Sq¹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import AdamsExtension using (Stage)
open import StableTower using (module Step₁₂)
open import StableProfiles
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first; first-word; first-first; module AtClass; module Append)
import SteenrodRightOne as Words
import SteenrodTransport as Move
import RepresentedSteenrodBasis as Universal
import StableTerminal as Terminal
open IsGroupHom

private
  fundamental : {X : Pointed₀} (x : fst (H X 46)) →
    fst (first {X} 46) x ≡ Sq.SqRed⁺ 46 1 x
  fundamental {X} x = At.R.faithful X 47 _ _
    (first-word {X = X} {n = 46} x ∙ sym (At.R.square X 46 1 x))

  pull-one : {X Y : Pointed₀} (f : X →∙ Y) (x : fst (H Y 46)) →
    coHomFun∙ 47 f (fst (first {Y} 46) x) ≡ fst (first {X} 46) (coHomFun∙ 46 f x)
  pull-one f x = cong (coHomFun∙ 47 f) (fundamental x) ∙ Sq.SqRed⁺-natural 46 1 f x
    ∙ sym (fundamental _)

module AtTower (s : Stage 32 34 P10 P11 R11) (v : Step₁₂.Choice s) where
  module M = Terminal.At s v
  open M using (X; K; x; a; f; axis)
  module Y = AtClass X 46 x using (act)
  module Z = AtClass K 46 ST.∣ idfun∙ K ∣₂ using (act)
  module F = Move.Raise {X} {M.E.L} 67 M.F.connects 46 M.inc x

  read : (r : ℕ) → r ≤ 21 → AbGroupHom (H X (46 + r)) (H K (47 + r))
  read r h = compGroupHom (fst M.F.connects (46 + r) (≤-+ˡ h)) (coHomHom∙ (47 + r) axis)

  abstract
    right : (r : ℕ) (h : r ≤ 21) (z : fst (Words.V r)) →
      fst (read r h) (fst (Y.act r (45 + r)) z)
        ≡ fst (Z.act (suc r) (46 + r)) (fst (Words.right r) z)
    right r h z = cong (coHomFun∙ (47 + r) axis) (F.natural r (45 + r) refl (≤-+ˡ h) z)
      ∙ Move.Along.natural axis 47 (fst (fst M.F.connects 46 M.inc) x) r (46 + r) refl z
      ∙ cong (λ t → fst (AtClass.act K 47 t r (46 + r)) z)
        (cong (coHomFun∙ 47 axis) M.image ∙ pull-one axis a ∙ cong (fst (first {K} 46)) M.bottom)
      ∙ sym (Append.right K 46 ST.∣ idfun∙ K ∣₂ r (46 + r) z)

    test : (r : ℕ) → r ≤ 21 → (z : fst (Words.V r)) →
      isInKer (Y.act r (45 + r)) z → isInKer (Words.right r) z
    test r h z p = Universal.At.mono 45 (suc r)
      (suc-≤-suc (suc-≤-suc (≤-trans h (23 , refl)))) _
      (sym (right r h z) ∙ cong (fst (read r h)) p ∙ pres1 (snd (read r h)))

    full : (r : ℕ) → r ≤ 20 → isSurjective (Y.act r (45 + r))
    full r h = Universal.At.Class.realizes 45 r (suc-≤-suc (≤-trans h (25 , refl))) f x refl
      (M.onto (12 + r) (≤-+ˡ h))

    square-zero : fst (first {X} 46) x ≡ 0ₕ∙ 47
    square-zero = M.L.R.mono 47 (≤-trans (≤-+ˡ {k = 1} b) ≤-refl)
      (fst (snd (snd (fst (snd (snd s))))) 12 (20 , refl)) _
      (cong (fst (fst M.F.connects 47 b)) (fundamental x)
        ∙ At.R.faithful M.E.L 48 _ _ (snd M.F.connects 46 1 M.inc b x
          ∙ sym (first-word {X = M.E.L} {n = 47} _))
        ∙ cong (fst (first {M.E.L} 47)) M.image ∙ first-first {X = M.E.L} {n = 46} a)
      where
      b : 47 ≤ 67
      b = 20 , refl
