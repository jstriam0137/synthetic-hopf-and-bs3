{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsObservation where

-- Geometric step of a finite Adams construction. Exactness gives
-- simultaneous observations by finite choice. The comparison with
-- the preceding layer belongs to the actual homotopy fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import SteenrodChains
open import SteenrodBasisCoverage

private module SteenrodDifferential where
  -- An entire Steenrod differential from its values on generators.
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-assoc)
  open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-+ˡ)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal
  import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
  open import AdamsContraction using (module Maps)
  open import AdamsTerms using (H; module At)
  open import SteenrodShift using (Shift; module On; pull)

  module AtLayer {X Y Z : Pointed₀} (b D : ℕ) (P Q : Profile)
    (x : (i : ℕ) → fst (H X (suc b + shift P i)))
    (y : (i : ℕ) → fst (H Y (2 + (b + shift Q i))))
    (q : Z →∙ X) (F : Shift 1 (suc b + D) Z Y) where
    private
      module A = At.Classes X P b x using (actual; strand; term)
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
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective; isInKer; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Evaluation
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import FiniteApproximations using (FiniteType)
import FiniteTowerSpaces as Spaces
open import AdamsTerms using (H)
open import FreeSteenrodLayer using (module Layer)
open import SingleEMBasis using (below)
open import AdamsStage
import SteenrodShift as Shift
module Diff = SteenrodDifferential using (module AtLayer)
open IsGroupHom

module Build (b D : ℕ) (w : Window b D) (P Q : Profile) (r : Rows)
  (indices : True (Tests.degrees Q D))
  (graded : (i : ℕ) → i < count Q → True (all (good P (shift Q i)) (r i)))
  (X : Pointed₀) (o : Spots P (suc b) X) (ready : State.Ready P (suc b) X o D) where
  module A = State P (suc b) X o using (read; module S; module E)
  module B = Layer Q b using (Idx; factors; at; reads; L; fundamental; strand; expression)
  module E = A.E using (connected; m; L; expression; fundamental; strand; at)
  module S = A.S using (q; projection; next)
  Y = S.next
  base = suc b
  top = base + D
  private
    c = fst ready
    small = fst (snd ready)
    onto = fst (snd (snd ready))
    target = E.connected
    module L = Shift.Boundary b S.q (isConnectedSubtr (2 + b) 1 c) target
      using (module AtBound; module E; module R)
    limit = suc b + suc b
    bound : suc top ≤ limit
    bound = ≤-trans ≤-sucℕ w
  module F = L.AtBound top bound using (connects)
  high = Tests.high Q D indices
  ok : (u : ℕ) → u ≤ D → suc (base + u) ≤ limit
  ok u h = ≤-trans (≤-+ˡ {k = 1} (≤-+ˡ h)) bound
  module R (u : ℕ) (h : u ≤ D) = L.R (base + u) (ok u h) using (δ; mono; realize; kernel; boundary)
  δ : (u : ℕ) → u ≤ D → AbGroupHom (H Y (base + u)) (H E.L (suc (base + u)))
  δ u h = fst F.connects (base + u) (≤-+ˡ h)

  abstract
    connected : isConnected (2 + b) (typ Y)
    connected = L.E.connected

    finite : FiniteType (typ Y)
    finite = Spaces.Tower.next (count P) E.m (fst S.q) small

    lower-onto : (u : ℕ) → u ≤ D → isSurjective (coHomHom∙ {G = ℤ/2} (base + u) S.q)
    lower-onto zero h x = T.∣ 0ₕ∙ _ , pres1 (snd (coHomHom∙ {G = ℤ/2} _ S.q))
      ∙ isContr→isProp (below X (base + 0) (subst (λ j → isConnected (2 + j) (typ X))
        (sym (Cubical.Data.Nat.+-zero base)) c)) _ _ ∣₁
    lower-onto (suc u) h = subst (λ d → isSurjective (coHomHom∙ {G = ℤ/2} d S.q))
      (sym (+-suc base u)) (onto u (≤-trans ≤-sucℕ h))

    mono : (u : ℕ) (h : u ≤ D) → isInjective (δ u h)
    mono u h = R.mono u h (lower-onto u h)

  private
    shifted = λ (i : B.Idx) → shift Q (fst i)
    inside : (i : B.Idx) → shifted i ≤ D
    inside i = high (fst i) (<ᵗ→< (snd i))

  boundary : (i : B.Idx) → fst (H E.L (suc (base + shifted i)))
  boundary i = E.expression (shifted i) (r (fst i))

  Choice : (i : B.Idx) → Type
  Choice i = Σ[ g ∈ (Y →∙ B.factors i) ] fst (δ (shifted i) (inside i)) ST.∣ g ∣₂ ≡ boundary i

  Realization : Type
  Realization = (i : B.Idx) → Choice i

  -- Read the incidence relation before using the inverse of evaluation.
  abstract
    incidence : (v : Realization) (i : B.Idx) →
      coHomFun∙ (suc (base + shifted i)) (Evaluation.Evaluation.E.evaluation S.q) (boundary i)
      ≡ fst (LES.Sequence.connecting S.projection ℤ/2 (base + shifted i)) ST.∣ fst (v i) ∣₂
    incidence v i = cong (coHomFun∙ _ (Evaluation.Evaluation.E.evaluation S.q)) (sym (snd (v i)))
      ∙ R.boundary (shifted i) (inside i) ST.∣ fst (v i) ∣₂

  Cycles : Type
  Cycles = (i : B.Idx) → isInKer (A.read (shifted i)) (boundary i)

  abstract
    realize : Cycles → T.∥ Realization ∥₁
    realize cycles = finite-choice Choice λ i → T.rec T.squash₁
      (λ z → ST.elim
        {B = λ x → fst (δ (shifted i) (inside i)) x ≡ boundary i → T.∥ Choice i ∥₁}
        (λ _ → isSetΠ λ _ → isProp→isSet T.squash₁) (λ g e → T.∣ g , e ∣₁) (fst z) (snd z))
      (R.realize (shifted i) (inside i) (boundary i) (cycles i))

  module Chosen (v : Realization) where
    observations : Spots Q b Y
    observations i = fst (v i)
    module N = State Q b Y observations using (module S; read; module From; Ready)
    module Tgt = N.From P r using (Presented; Realized; Arrow)
    module M = Diff.AtLayer b D Q P B.fundamental E.fundamental N.S.q F.connects
      using (map; module Rule)

    abstract
      read-coordinate : (i : B.Idx) →
        fst (N.read (shifted i)) (B.fundamental (fst i)) ≡ ST.∣ observations i ∣₂
      read-coordinate i = cong (fst (N.read (shifted i))) (B.reads i)
        ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)

      on-generator : (i : ℕ) (a : i < count Q) →
        fst (M.map (shift Q i) (high i a)) (B.fundamental i) ≡ E.expression (shift Q i) (r i)
      on-generator i a = cong (fst (δ (shift Q i) (high i a))) (read-coordinate j)
        ∙ cong (λ z → fst (δ (shift Q i) z) ST.∣ observations j ∣₂)
          (isProp≤ (high i a) (inside j)) ∙ snd (v j)
        where
        j : B.Idx
        j = i , <→<ᵗ a

    module Real = M.Rule r high graded on-generator using (realizes)

    abstract
      presented : Tgt.Presented D
      presented u _ h = M.map u h , Real.realizes u h ,
        λ z → (λ p → cong (fst (δ u h)) p ∙ pres1 (snd (δ u h))) ,
          (λ p → mono u h (fst (N.read u) z) p)

      pull-onto : (u : ℕ) (h : u ≤ D) →
        ((x : fst (H E.L (suc (base + u)))) → isInKer (A.read u) x → isInIm (M.map u h) x) →
        isSurjective (N.read u)
      pull-onto u h exact x = T.map (λ z → fst z ,
        isInjective→isMono (δ u h) (mono u h) {x = fst (N.read u) (fst z)} {y = x} (snd z)) (exact (fst (δ u h) x) (R.kernel u h x))
