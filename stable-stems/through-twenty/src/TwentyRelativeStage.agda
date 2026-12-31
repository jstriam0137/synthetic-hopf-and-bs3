{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeStage where

-- The corrected fourth-stage equations are realizable. In degree
-- 64 the adjusted evaluation is still surjective, so the relation
-- in the next row follows from its formal boundary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-+ˡ)
open import Cubical.Algebra.AbGroup.Base

private module Differential where
  -- An entire Steenrod differential from its values on generators.
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal
  import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import AdamsContraction using (module Maps)
  open import AdamsTerms using (H; module At)
  open import SteenrodShift using (Shift; module On; pull)

  module AtLayer {X Y Z : Pointed₀} (b D : ℕ) (P Q : Profile)
    (x : (i : ℕ) → fst (H X (suc b + shift P i)))
    (y : (i : ℕ) → fst (H Y (2 + (b + shift Q i))))
    (q : Z →∙ X) (F : Shift 1 (suc b + D) Z Y) where
    private
      module A = At.Classes X P b x
      module B = At.Classes Y Q (suc b) y
        using (module Full; expression; homogeneous; projected; strand)
      module V = At Y using (module R; project; retract)
      base = suc b
      module W = On {1} {base + D} {Z} {Y} F using (word)
      module U = On {0} {base + D} {X} {Z} (pull q (base + D)) using (word)

    map : (u : ℕ) → u ≤ D → AbGroupHom (H X (base + u)) (H Y (2 + (b + u)))
    map u h = compGroupHom (coHomHom∙ _ q) (fst F _ (≤-+ˡ h))

    module Rule (r : Rows)
      (bound : (i : ℕ) → i < count P → shift P i ≤ D)
      (graded : (i : ℕ) → i < count P → True (all (good Q (shift P i)) (r i)))
      (law : (i : ℕ) (a : i < count P) →
        fst (map (shift P i) (bound i a)) (x i) ≡ B.expression (shift P i) (r i)) where

      abstract
        realizes : (u : ℕ) (h : u ≤ D) → Maps.Realizes (A.strand u) (B.strand u) r (map u h)
        realizes u h (i # w) (a , p) =
          sym (V.retract _ _) ∙ cong (fst (V.project (suc (b + u))))
            (W.word m w ok z (base + u) path stop _ pulled
              ∙ cong (V.R.Words.evaluate w)
                (cong (fst (V.R.embed (suc m))) (law i a)
                  ∙ B.homogeneous (shift P i) (r i) (graded i a))
              ∙ sym (B.Full.action 16 w (r i)))
            ∙ B.projected u (column r (i # w))
          where
          m : ℕ
          m = base + shift P i
          ok : m ≤ base + D
          ok = ≤-+ˡ (bound i a)
          stop : base + u ≤ base + D
          stop = ≤-+ˡ h
          z : fst (H Z m)
          z = fst (coHomHom∙ m q) (x i)
          path : HopfInvariantOne.Geometry.ReducedSquaresIntoTotal.output m w ≡ base + u
          path = Stable.output-degree m w ∙ sym (+-assoc base (shift P i) (degree w))
               ∙ cong (base +_) p
          pulled : fst (At.R.embed Z (base + u)) (fst (coHomHom∙ _ q) (A.term u (i # w))) ≡
            At.R.Words.evaluate Z w (fst (At.R.embed Z m) z)
          pulled = U.word m w ok (x i) (base + u) path stop (A.term u (i # w)) (A.actual u (i # w) p)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ; <ᵗ→<)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import SteenrodChains using (count; shift)
open import AdamsStage using (Spots; module State; module Tests)
open import AdamsTerms using (H)
open import StableProfiles using (P2; P3; R3)
open import FreeSteenrodLayer using (module Layer)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L; module J; module With; module Pull)
open import TwentyRelativeCertificate using (module Fixed; cycles; row-shape; row-test)
import AdamsContraction as Chain
import ColumnCoverage
import SteenrodShift as Shift
open ST using (∣_∣₂)

module M = Layer Q 41
private
  module N = Layer P2 43 using (strand)
  high = Tests.high Q 22 tt
  low = Tests.low Q 22 tt
  module Basis = J.AtDegree.InRange 21 (20 , refl) using (generate)

module At (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module C = On l X o
  module A = State P3 42 X o
  module D = State P 42 C.B C.adjusted
  module U = With l
  private module Tst = Fixed l using (onto; outgoing; row; section)
  module W = Shift.Boundary 41 C.F.q (isConnectedSubtr 43 1 (C.connected (fst ready))) L.connected
  module E = W.AtBound 64 (19 , refl)
  private module H64 = W.R 64 (19 , refl) using (mono; δ)
  private
    module V = U.AtSpace X o using (square)
    module Mapped (u : ℕ) = ColumnCoverage.At (L.strand u) (J.strand u) Tst.row
      (U.Sub.map u) (Pull.realizes l u)
    module Right = Mapped.Section 21 Tst.section Tst.onto using (onto)

    shifted : M.Idx → ℕ
    shifted i = shift Q (fst i)

    inside : (i : M.Idx) → shifted i ≤ 22
    inside i = high (fst i) (<ᵗ→< (snd i))

    abstract
      square : (u : ℕ) (x : fst (H L.L (43 + u))) →
        coHomFun∙ (43 + u) C.j (fst (D.read u) x) ≡ fst (A.read u) (fst (U.Sub.map u) x)
      square u x = Exact.Functor.compose ℤ/2 (43 + u) C.j C.F.q x
        ∙ cong (λ z → coHomFun∙ (43 + u) z x) V.square
        ∙ sym (Exact.Functor.compose ℤ/2 (43 + u) A.S.q U.ψ x)

      restrict : isInjective (coHomHom∙ {G = ℤ/2} 64 C.j)
      restrict = C.A.Connected.detects (isConnectedSubtr 3 41 (fst ready))

      off-middle : (i : M.Idx) → isInjective (coHomHom∙ {G = ℤ/2} (43 + shifted i) C.j)
      off-middle (0 , _) = C.A.low 47 (15 , refl)
      off-middle (1 , _) = C.A.low 54 (8 , refl)
      off-middle (2 , _) = C.A.low 56 (6 , refl)
      off-middle (3 , _) = C.A.low 61 (1 , refl)
      off-middle (4 , _) = C.A.low 62 (0 , refl)
      off-middle (5 , _) = restrict

  comparison : (u : ℕ) (x : fst (H L.L (43 + u))) →
    coHomFun∙ (43 + u) C.j (fst (D.read u) x) ≡ fst (A.read u) (fst (U.Sub.map u) x)
  comparison = square

  abstract
    sur : isSurjective (D.read 21)
    sur x = T.rec T.squash₁ (λ { (v , e) → T.map (λ { (w , h) →
      w , isInjective→isMono (coHomHom∙ {G = ℤ/2} 64 C.j) restrict
        {x = fst (D.read 21) w} {y = x} (square 21 w ∙ cong (fst (A.read 21)) h ∙ e) })
      (Right.onto Basis.generate v) }) (fst (snd (snd ready)) 21 (11 , refl) (coHomFun∙ 64 C.j x))

    mono : isInjective H64.δ
    mono = H64.mono sur

    closed : (i : M.Idx) → isInKer (D.read (shifted i)) (L.expression (shifted i) (R (fst i)))
    closed i = off-middle i _ (square n (L.expression n (R (fst i)))
      ∙ cong (fst (A.read n)) (Mapped.send n (R (fst i)) (row-shape (fst i) (<ᵗ→< (snd i))))
      ∙ snd (snd (snd t) (J.expression n (Tst.outgoing (fst i))))
        (Chain.Maps.cycle (J.strand n) (N.strand n) R3 (fst t) (fst (snd t))
          (Tst.outgoing (fst i)) (fst (cycles l i)) (snd (cycles l i))))
      where
      n : ℕ
      n = shifted i
      t : Σ[ g ∈ A.From.Arrow P2 R3 n ] A.From.Compared P2 R3 n g
      t = presented n (low (fst i) (<ᵗ→< (snd i))) (Cubical.Data.Nat.Order.≤-trans (inside i) (10 , refl))

  δ : (u : ℕ) → u ≤ 22 → AbGroupHom (H C.next (42 + u)) (H L.L (43 + u))
  δ u h = fst E.connects (42 + u) (≤-+ˡ h)

  boundary : (i : M.Idx) → fst (H L.L (43 + shifted i))
  boundary i = L.expression (shifted i) (R (fst i))

  Choice : (i : M.Idx) → Type
  Choice i = Σ[ f ∈ (C.next →∙ M.factors i) ] fst (δ (shifted i) (inside i)) ∣ f ∣₂ ≡ boundary i

  Realization : Type
  Realization = (i : M.Idx) → Choice i

  abstract
    exists : T.∥ Realization ∥₁
    exists = finite-choice Choice λ i → T.rec T.squash₁
      (λ z → ST.elim
        {B = λ x → fst (δ (shifted i) (inside i)) x ≡ boundary i → T.∥ Choice i ∥₁}
        (λ _ → isSetΠ λ _ → isProp→isSet T.squash₁) (λ g e → T.∣ g , e ∣₁) (fst z) (snd z))
      (W.R.realize (42 + shifted i) (Cubical.Data.Nat.Order.≤-trans
        (Cubical.Data.Nat.Order.≤-+ˡ {k = 1} (≤-+ˡ {k = 42} (inside i))) (19 , refl))
        (boundary i) (closed i))

  module Given (v : Realization) where
    module O = State Q 41 C.next (λ i → fst (v i))
    module Action = Differential.AtLayer 41 22 Q P M.fundamental L.fundamental O.S.q E.connects

    private
      abstract
        letter : (i : ℕ) (h : i < count Q) →
          fst (Action.map (shift Q i) (high i h)) (M.fundamental i) ≡ L.expression (shift Q i) (R i)
        letter i h = cong (fst (Action.map (shift Q i) (high i h))) (M.reads j)
          ∙ cong (fst (δ (shift Q i) (high i h))) (cong ∣_∣₂
            (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (42 + shift Q i)) refl))
          ∙ cong (λ z → fst (δ (shift Q i) z) ∣ fst (v j) ∣₂)
            (Cubical.Data.Nat.Order.isProp≤ (high i h) (inside j)) ∙ snd (v j)
          where
          j : M.Idx
          j = i , <→<ᵗ h

    module Law = Action.Rule R high row-shape letter

    abstract
      relation : isInKer (O.read 22) (M.expression 22 test)
      relation = mono _ (Chain.Maps.cycle (M.strand 22) (L.strand 22) R (Action.map 22 (0 , refl))
        (Law.realizes 22 (0 , refl)) test tt row-test)
