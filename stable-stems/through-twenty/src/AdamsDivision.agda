{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsDivision where

-- The finite comparison gives genuine division by two on both
-- groups needed in degrees 45 and 46. No completion or limiting
-- argument is used, and the spherical representatives stay truncated.

open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import AdamsExtension using (Stage)
open import AdamsProfiles

private module AdamsBottomSphere where
  -- The lowest axis is a string of Sq¹'s. Read it on the repeated
  -- degree-two lifts of the identity map of S³².
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Fin.Base using (fzero)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import AdamsTerms using (H)
  open import AdamsAugmentation using (module Origin)
  open import AdamsEight
  open import AdamsDoubleReadout using (module Component; module At)

  module Test = At 30 using (module Move; Hit)
  abstract
    hit₀ : (t : T₀) → Test.Hit Origin.X Origin.S.generator
    hit₀ t = T.∣ idfun∙ Origin.X , (λ e → Origin.S.nonzero
      (sym (Exact.Functor.identity ℤ/2 32 Origin.X Origin.S.generator) ∙ e)) ∣₁

  private module Read₁ (s : Stage 22 31 P0 P0 R0) (v : Step₁.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₁.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P0 31 (fst s) o (Step₁.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P0 31 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₁.M.B.boundary s fzero)
        (Step₁.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₁.M.B.E.L s) 33)) _)

  abstract
    hit₁ : (t : T₁) → Test.Hit (fst (x₁ t)) ST.∣ fst (snd (x₁ t)) fzero ∣₂
    hit₁ t = Read₁.carry (x₀ (fst t)) (snd t) (hit₀ (fst t))

  private module Read₂ (s : Stage 22 30 P0 P1 R1) (v : Step₂.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₂.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P1 30 (fst s) o (Step₂.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P1 30 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₂.M.B.boundary s fzero)
        (Step₂.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₂.M.B.E.L s) 33)) _)

  abstract
    hit₂ : (t : T₂) → Test.Hit (fst (x₂ t)) ST.∣ fst (snd (x₂ t)) fzero ∣₂
    hit₂ t = Read₂.carry (x₁ (fst t)) (snd t) (hit₁ (fst t))

  private module Read₃ (s : Stage 22 29 P1 P2 R2) (v : Step₃.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₃.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P2 29 (fst s) o (Step₃.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P2 29 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₃.M.B.boundary s fzero)
        (Step₃.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₃.M.B.E.L s) 33)) _)

  abstract
    hit₃ : (t : T₃) → Test.Hit (fst (x₃ t)) ST.∣ fst (snd (x₃ t)) fzero ∣₂
    hit₃ t = Read₃.carry (x₂ (fst t)) (snd t) (hit₂ (fst t))

  private module Read₄ (s : Stage 22 28 P2 P3 R3) (v : Step₄.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₄.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P3 28 (fst s) o (Step₄.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P3 28 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₄.M.B.boundary s fzero)
        (Step₄.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₄.M.B.E.L s) 33)) _)

  abstract
    hit₄ : (t : T₄) → Test.Hit (fst (x₄ t)) ST.∣ fst (snd (x₄ t)) fzero ∣₂
    hit₄ t = Read₄.carry (x₃ (fst t)) (snd t) (hit₃ (fst t))

  private module Read₅ (s : Stage 22 27 P3 P4 R4) (v : Step₅.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₅.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P4 27 (fst s) o (Step₅.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P4 27 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₅.M.B.boundary s fzero)
        (Step₅.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₅.M.B.E.L s) 33)) _)

  abstract
    hit₅ : (t : T₅) → Test.Hit (fst (x₅ t)) ST.∣ fst (snd (x₅ t)) fzero ∣₂
    hit₅ t = Read₅.carry (x₄ (fst t)) (snd t) (hit₄ (fst t))

  private module Read₆ (s : Stage 22 26 P4 P5 R5) (v : Step₆.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₆.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P5 26 (fst s) o (Step₆.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P5 26 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₆.M.B.boundary s fzero)
        (Step₆.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₆.M.B.E.L s) 33)) _)

  abstract
    hit₆ : (t : T₆) → Test.Hit (fst (x₆ t)) ST.∣ fst (snd (x₆ t)) fzero ∣₂
    hit₆ t = Read₆.carry (x₅ (fst t)) (snd t) (hit₅ (fst t))

  private module Read₇ (s : Stage 22 25 P5 P6 R6) (v : Step₇.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₇.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P6 25 (fst s) o (Step₇.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P6 25 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₇.M.B.boundary s fzero)
        (Step₇.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₇.M.B.E.L s) 33)) _)

  abstract
    hit₇ : (t : T₇) → Test.Hit (fst (x₇ t)) ST.∣ fst (snd (x₇ t)) fzero ∣₂
    hit₇ t = Read₇.carry (x₆ (fst t)) (snd t) (hit₆ (fst t))

  private module Read₈ (s : Stage 22 24 P6 P7 R7) (v : Step₈.Choice s) where
    private o = fst (snd s)
    abstract
      carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₈.M.B.Y s) ST.∣ fst (v fzero) ∣₂
      carry = Test.Move.simple P7 24 (fst s) o (Step₈.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
        (Component.reads P7 24 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₈.M.B.boundary s fzero)
        (Step₈.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₈.M.B.E.L s) 33)) _)

  abstract
    hit₈ : (t : T₈) → Test.Hit (fst (x₈ t)) ST.∣ fst (snd (x₈ t)) fzero ∣₂
    hit₈ t = Read₈.carry (x₇ (fst t)) (snd t) (hit₇ (fst t))

private module AdamsConeRange where
  -- The comparison starts at degree 33, but the fibre is known to be
  -- connected only through the lower end of the stable range. Fill in
  -- the intervening degrees from the last geometric presentation.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  open import SingleEMBasis using (below)
  open import AdamsEight using (module Step₈)
  import AdamsTerminal as Terminal
  import MooreClass as Class
  open IsGroupHom

  interval : (P : ℕ → Type) (N : ℕ) → ((i : ℕ) → i ≤ 8 → P i) →
    ((r : ℕ) → r ≤ N → P (9 + r)) → (i : ℕ) → i ≤ 9 + N → P i
  interval P N lo hi i h = dispatch (splitℕ-≤ 9 i)
    where
    dispatch : (9 ≤ i) ⊎ (i < 9) → P i
    dispatch (inr p) = lo i (pred-≤-pred p)
    dispatch (inl (r , p)) = let e = +-comm 9 r ∙ p in
      subst P e (hi r (≤-+-cancelˡ {k = 9} (subst (_≤ 9 + N) (sym e) h)))

  module At (s : Stage 22 24 P6 P7 R7) (v : Step₈.Choice s) where
    module M = Terminal.At s v using (X; x; f; K; connected; onto)
    open M using (X; x)
    module H = Class.At 30 X x using (S; C; module D; Target)
    open H using (S; C)
    private
      source : (i : ℕ) → i ≤ 9 → (z : coHomRed (22 + i) ℤ/2 X) → z ≡ 0ₕ∙ _
      source zero h z = isContr→isProp (below X 22 (connected-type-≤ 24 25 ≤-sucℕ M.connected)) z _
      source 1 h z = isContr→isProp (below X 23 M.connected) z _
      source (suc (suc i)) h z = T.rec (ST.squash₂ _ _) (λ w → sym (snd w)
        ∙ cong (fst g) (isContr→isProp trivial (fst w) _) ∙ pres1 (snd g))
        (M.onto i (≤-trans hi (15 , refl)) z)
        where
        hi : i ≤ 7
        hi = pred-≤-pred (pred-≤-pred h)
        g = coHomHom∙ {G = ℤ/2} (24 + i) M.f
        trivial = below M.K (24 + i) (connected-type-≤ (26 + i) 33
          (≤-+ˡ {k = 26} hi) (isConnectedEM 32))

      module E (i : ℕ) = LES.Sequence H.D.double ℤ/2 (23 + i)
      module U (i : ℕ) = LES.Suspension ℤ/2 (22 + i)

    abstract
      suspended : (i : ℕ) → i ≤ 9 → (z : coHomRed (23 + i) ℤ/2 S) → z ≡ 0ₕ∙ _
      suspended i h z = sym (U.up-down i {A = X} z)
        ∙ cong (fst (U.up i {A = X})) (source i h (fst (U.down i {A = X}) z))
        ∙ pres1 (snd (U.up i {A = X}))

      cone : (i : ℕ) → i ≤ 8 → (z : coHomRed (24 + i) ℤ/2 C) → z ≡ 0ₕ∙ _
      cone i h z = T.rec (ST.squash₂ _ _) (λ w → sym (snd w)
        ∙ cong (fst (E.connecting i)) (suspended i (≤-trans h ≤-sucℕ) (fst w))
        ∙ pres1 (snd (E.connecting i)))
        (E.kernel-quotient-image-connecting i z
          (suspended (suc i) (suc-≤-suc h) (fst (E.E⁺.quotient-pullback i) z)))

      target : (i : ℕ) → i ≤ 8 → (z : coHomRed (24 + i) ℤ/2 H.Target) → z ≡ 0ₕ∙ _
      target i h z = isContr→isProp (below H.Target (24 + i) (connected-type-≤ (26 + i) 34
          (≤-+ˡ {k = 26} h) (isConnectedEM 33))) z _

private module Detection where
  -- The fundamental test on the last fibre. A relation among the
  -- operations on x is killed by RIGHT multiplication by Sq¹.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.Fin.Base using (fzero)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
  open import AdamsEight using (module Step₈)
  open import AdamsTerms using (H; module At)
  open import SteenrodOnClasses using (first; first-word; first-first; module AtClass; module Append)
  import SteenrodRightOne as Words
  import SteenrodTransport as Move
  import RepresentedSteenrodBasis as Universal
  import AdamsTerminal as Terminal
  open IsGroupHom

  private
    fundamental : {X : Pointed₀} (x : fst (H X 32)) →
      fst (first {X} 32) x ≡ Sq.SqRed⁺ 32 1 x
    fundamental {X} x = At.R.faithful X 33 _ _
      (first-word {X = X} {n = 32} x ∙ sym (At.R.square X 32 1 x))

    pull-one : {X Y : Pointed₀} (f : X →∙ Y) (x : fst (H Y 32)) →
      coHomFun∙ 33 f (fst (first {Y} 32) x) ≡ fst (first {X} 32) (coHomFun∙ 32 f x)
    pull-one f x = cong (coHomFun∙ 33 f) (fundamental x) ∙ Sq.SqRed⁺-natural 32 1 f x
      ∙ sym (fundamental _)

  module AtTower (s : Stage 22 24 P6 P7 R7) (v : Step₈.Choice s) where
    module M = Terminal.At s v
    open M using (X; K; x; a; f; axis)
    module Y = AtClass X 32 x using (act)
    module Z = AtClass K 32 ST.∣ idfun∙ K ∣₂ using (act)
    module F = Move.Raise {X} {M.E.L} 47 M.F.connects 32 M.inc x

    read : (r : ℕ) → r ≤ 15 → AbGroupHom (H X (32 + r)) (H K (33 + r))
    read r h = compGroupHom (fst M.F.connects (32 + r) (≤-+ˡ h)) (coHomHom∙ (33 + r) axis)

    abstract
      right : (r : ℕ) (h : r ≤ 15) (z : fst (Words.V r)) →
        fst (read r h) (fst (Y.act r (31 + r)) z)
          ≡ fst (Z.act (suc r) (32 + r)) (fst (Words.right r) z)
      right r h z = cong (coHomFun∙ (33 + r) axis) (F.natural r (31 + r) refl (≤-+ˡ h) z)
        ∙ Move.Along.natural axis 33 (fst (fst M.F.connects 32 M.inc) x) r (32 + r) refl z
        ∙ cong (λ t → fst (AtClass.act K 33 t r (32 + r)) z)
          (cong (coHomFun∙ 33 axis) M.image ∙ pull-one axis a ∙ cong (fst (first {K} 32)) M.bottom)
        ∙ sym (Append.right K 32 ST.∣ idfun∙ K ∣₂ r (32 + r) z)

      test : (r : ℕ) → r ≤ 15 → (z : fst (Words.V r)) →
        isInKer (Y.act r (31 + r)) z → isInKer (Words.right r) z
      test r h z p = Universal.At.mono 31 (suc r)
        (suc-≤-suc (suc-≤-suc (≤-trans h (15 , refl)))) _
        (sym (right r h z) ∙ cong (fst (read r h)) p ∙ pres1 (snd (read r h)))

      full : (r : ℕ) → r ≤ 14 → isSurjective (Y.act r (31 + r))
      full r h = Universal.At.Class.realizes 31 r (suc-≤-suc (≤-trans h (17 , refl))) f x refl
        (M.onto (8 + r) (≤-+ˡ h))

      square-zero : fst (first {X} 32) x ≡ 0ₕ∙ 33
      square-zero = M.L.R.mono 33 (≤-trans (≤-+ˡ {k = 1} b) ≤-refl)
        (fst (snd (snd (fst (snd (snd s))))) 8 (14 , refl)) _
        (cong (fst (fst M.F.connects 33 b)) (fundamental x)
          ∙ At.R.faithful M.E.L 34 _ _ (snd M.F.connects 32 1 M.inc b x
            ∙ sym (first-word {X = M.E.L} {n = 33} _))
          ∙ cong (fst (first {M.E.L} 33)) M.image ∙ first-first {X = M.E.L} {n = 32} a)
        where
        b : 33 ≤ 47
        b = 14 , refl

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; ·π')
open import AdamsTerms using (H)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import AdamsEight using (T₈; x₇; x₈; module Step₈)
open AdamsBottomSphere using (hit₈)
import AdamsTerminal as Terminal

import AdamsDoubleReadout as Read
import SuspendedSteenrod as Suspend
import MooreClass as Class
import SteenrodMooreComparison as Comparison
import RepresentedSteenrodBasis as Universal
import StableHalving as Half
open IsGroupHom

Divides : ℕ → Pointed₀ → Type
Divides k X = (z : π' (suc k) X) → T.∥ Σ[ t ∈ π' (suc k) X ] ·π' k t t ≡ z ∥₁

module From (s : Stage 22 24 P6 P7 R7) (v : Step₈.Choice s) where
  module M = Terminal.At s v using (X; x; finite; connected)
  open M using (X; x)
  module E = Class.At 30 X x using (S; C; q; a; Extension; exists; module Class)
  module L = AdamsConeRange.At s v using (suspended; cone; target)
  module D = Detection.AtTower s v using (test; full; square-zero)
  module A = Suspend.Above 31 X x using (square; onto; kernel)
  module K = Comparison.Cone 32 X E.a (L.suspended 9 ≤-refl) using (module Class)
  private module J = Half.At 22 X M.connected M.finite using (module Range)
  Hit = Read.At.Hit 30 X x

  private module Witness (hit : Hit) (w : E.Extension) where
    f = fst w
    y = ST.∣ f ∣₂
    square = E.Class.square y (snd w) hit
      (Suspend.Bottom.spans 32 E.S E.a (A.onto 0 (D.full 0 zero-≤)))
      (A.square D.square-zero)
    module B = K.Class y (snd w) square using (onto; mono)
    g : (d : ℕ) → AbGroupHom (H (Class.At.Target 30 X x) d) (H E.C d)
    g d = coHomHom∙ {G = ℤ/2} d f
    abstract
      high : (r : ℕ) → r ≤ 14 → isSurjective (g (33 + r))
      high r h = Universal.At.Class.full 32 r (suc-≤-suc (≤-trans h (18 , refl))) f y refl
        (B.onto 14 (λ i b → A.onto i (D.full i b)) r h)

      faithful : (r : ℕ) → r ≤ 15 → isInjective (g (33 + r))
      faithful r h = Universal.At.Class.faithful 32 r (suc-≤-suc (≤-trans h (17 , refl))) f y refl
        (B.mono 15 (λ i b z p → D.test i b z (A.kernel i z p)) r h)

      onto : (i : ℕ) → i ≤ 23 → isSurjective (g (2 + (i + 22)))
      onto i h = subst (λ k → isSurjective (g (2 + k))) (+-comm 22 i)
        (AdamsConeRange.interval (λ j → isSurjective (g (24 + j))) 14
          (λ j b z → T.∣ 0ₕ∙ _ , pres1 (snd (g (24 + j))) ∙ sym (L.cone j b z) ∣₁)
          high i h)

      mono : (i : ℕ) → i ≤ 23 → isInjective (g (3 + (i + 22)))
      mono i h = subst (λ k → isInjective (g (3 + k))) (+-comm 22 i)
        (AdamsConeRange.interval (λ j → isInjective (g (24 + j))) 15
          (λ j b z _ → L.target j b z) faithful (suc i) (suc-≤-suc h))

    abstract
      lower : Divides 44 X
      lower = J.Range.spheres 19 7 (1 , refl) f (<→≢ (12 , refl))
        (λ i h → onto i (≤-trans h ≤-sucℕ)) (λ i h → mono i (≤-trans h ≤-sucℕ))

      upper : Divides 45 X
      upper = J.Range.spheres 20 7 ≤-refl f (<→≢ (13 , refl)) onto mono

  abstract
    lower : Hit → Divides 44 X
    lower h z = T.rec T.squash₁ (λ w → Witness.lower h w z) E.exists

    upper : Hit → Divides 45 X
    upper h z = T.rec T.squash₁ (λ w → Witness.upper h w z) E.exists

abstract
  degree45 : (t : T₈) → Divides 44 (fst (x₈ t))
  degree45 t = From.lower (x₇ (fst t)) (snd t) (hit₈ t)

  degree46 : (t : T₈) → Divides 45 (fst (x₈ t))
  degree46 t = From.upper (x₇ (fst t)) (snd t) (hit₈ t)
