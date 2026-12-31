{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeSeparation where

-- The corrected fifth observation separates the two surviving
-- fourth roots whenever the same realization is used for both.

open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module TwentyRelativeEndpoint where
  -- Compare lifts from the two towers. Equality of the two relative
  -- observations on D forces the ordinary fifth observation to vanish
  -- on every lift of their difference.

  private module OperationPull where
    -- The fifth reading on the adjusted tower restricts to the
    -- absolute d₀h₂ reading. This works for every comparison homotopy.

    import Cubical.HITs.SetTruncation as ST
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)

    private module FiberSquareComparison where
      -- Assemble homotopies on the individual EM coordinates into a
      -- compatible map of fibres. The map uses exactly the comparison path
      -- entering naturality of the cohomology boundary.
      open import Cubical.Foundations.Prelude
      open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
      import Cubical.Foundations.GroupoidLaws
      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Data.Fin.Base using (Fin)
      open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; evaluation)
      open ST using (∣_∣₂)

      module Over {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) (a : A →∙ C) (b : B →∙ D)
        (h : g ∘∙ a ≡ b ∘∙ f) where

        α : (x : typ A) → fst g (fst a x) ≡ fst b (fst f x)
        α x i = fst (h i) x

        private
          path = cong (fst b) (snd f) ∙ snd b
          adjust : α (pt A) ∙ path ≡ cong (fst g) (snd a) ∙ snd g
          adjust = cong fst (compPath-unique (α (pt A)) path refl
            (_ , compPath-filler' (α (pt A)) path)
            (_ , λ i → snd (h (~ i))))

        arrow : fiber∙ f →∙ fiber∙ g
        arrow .fst z = fst a (fst z) , α (fst z) ∙ (cong (fst b) (snd z) ∙ snd b)
        arrow .snd = cong (λ p → fst a (pt A) , p) adjust
          ∙ (λ i → snd a i , compPath-filler' (cong (fst g) (snd a)) (snd g) (~ i))

      module Coordinates {A B C : Pointed₀} {L : EMCoordinates}
        (f : A →∙ B) (g : Observations C L) (a : A →∙ C) (b : Observations B L) where
        private
          Ix = Fin (EMCoordinates.count L)
          TypeAt : Ix → Type
          TypeAt i = g i ∘∙ a ≡ b i ∘∙ f
          P = evaluation {L = L} g
          Q = evaluation {L = L} b
          assemble : ((i : Ix) → TypeAt i) → P ∘∙ a ≡ Q ∘∙ f
          assemble h i .fst x j = fst (h j i) x
          assemble h i .snd k j = snd (h j i) k

        abstract
          exists : ((i : Ix) → ∣ g i ∘∙ a ∣₂ ≡ ∣ b i ∘∙ f ∣₂) → T.∥ P ∘∙ a ≡ Q ∘∙ f ∥₁
          exists adjust = T.map assemble (finite-choice TypeAt (λ i → Iso.fun ST.PathIdTrunc₀Iso (adjust i)))

    open import Cubical.Foundations.Prelude hiding (Square)
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Data.Nat.Order using (_≤_; _<_)
    open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
    import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
    open import SteenrodChains using (count; shift; all; good)
    open import SteenrodBasisCoverage using (True; entries)
    open import AdamsStage using (Spots; module State)
    open import AdamsTerms using (H)
    open import StableProfiles using (P4; P5; R5)
    open import FreeSteenrodLayer using (module Layer)
    open import TwentyRelativeDomain
    open import TwentyRelativeEvaluation using (module L)
    import AdamsContraction as Chain
    open ST using (∣_∣₂)

    import AdamsObservation as Obs
    import FiberBoundaryNaturality as Natural
    import TwentyRelativeStage as Stage
    open Stage using (module M)

    open import TwentyRelativeLetter using (i₄; module Old; p; same)
    import StableFiberCohomology as ExactFiber

    private
      bare : (i : ℕ) → i < count P5 → True (all (good P4 (shift P5 i)) (R5 i))
      bare = entries 12 (λ i → all (good P4 (shift P5 i)) (R5 i)) tt

    module Along (X : Pointed₀) (o : Spots P4 41 X)
      (ready : State.Ready P4 41 X o 32)
      (Y : Pointed₀) (r : Spots Q 41 Y) (c : isConnected 43 (typ Y))
      (φ : X →∙ Y) where
      module A = State.S Q 41 Y r using (q; next; projection)
      module B = Obs.Build 40 32 (7 , refl) P4 P5 R5 tt bare X o ready
        using (module S; Y; Realization; δ; ok; high; mono)
      module V = ExactFiber.At.Range 40 A.q (isConnectedSubtr 42 1 c) M.connected ℤ/2 63 (18 , refl)
        using (δ)
      private
        module D = FiberSquareComparison.Coordinates {L = M.coordinates} B.S.q r φ (λ i → Old.at (i₄ i))
          using (exists)

      Square = A.q ∘∙ φ ≡ p ∘∙ B.S.q

      abstract
        square : ((i : M.Idx) → ∣ r i ∘∙ φ ∣₂ ≡ ∣ o (i₄ i) ∣₂) → T.∥ Square ∥₁
        square agrees = D.exists (λ i → agrees i ∙
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (42 + shift Q (fst i))) refl))

      module Given (h : Square) where
        module Arrow = FiberSquareComparison.Over B.S.q A.q φ p h using (α; arrow)
        open Arrow public using (arrow)
        private
          inside : 22 ≤ 32
          inside = B.high 6 (<ᵗ→< {n = 6} {m = 12} tt)
          module U = Natural.Along.For.Degree.Range B.S.q A.q φ p Arrow.α arrow (λ _ → refl)
            ℤ/2 63 40 40 (isConnectedSubtr 42 1 (fst ready)) Old.connected
            (isConnectedSubtr 42 1 c) M.connected (B.ok 22 inside) (18 , refl)
            using (natural)
        abstract
          reads : (v : B.Realization) (y : fst (H A.next 63)) →
            fst V.δ y ≡ M.expression 22 test → coHomFun∙ 63 arrow y ≡ ∣ fst (v (6 , tt)) ∣₂
          reads v y e = isInjective→isMono (B.δ 22 inside) (B.mono 22 inside)
            {x = coHomFun∙ 63 arrow y} {y = ∣ fst (v (6 , tt)) ∣₂}
            (sym (U.natural y) ∙ cong (coHomFun∙ 64 p) e ∙ same ∙ sym (snd (v (6 , tt))))

  private module Values where
    -- The corrected operation has a single value on D. In particular,
    -- the nuisance null track in the h₀³h₄ coordinate never needs choosing.

    open import Cubical.Foundations.Prelude
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import AdamsTerms using (H; module At)

    private module SparseObservation where
      -- A transgression cannot see a lift of the constant map if the
      -- individual generators in its row miss the shifted cohomology.
      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
      open import Cubical.Data.Nat.Order using (_≤_; ≤-+ˡ; ≤-refl; ≤SumLeft)
      open import Cubical.Data.List using (_∷_; [])
      open import Cubical.Data.Sigma using (_×_; ΣPathP)
      import Cubical.Foundations.GroupoidLaws
      open import Cubical.Data.Unit using (tt; Unit)
      open import Cubical.Data.Bool using (Bool→Type×)
      import Cubical.HITs.SetTruncation as ST
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
      import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
      import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
      import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
      import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
      open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
      open import SteenrodChains using (Profile; shift; Chain; Key; index; _#_; degree; all; good)
      open import SteenrodBasisCoverage using (True; valid)
      open import FreeSteenrodLayer using (module Layer)
      import SteenrodShift as Move
      import EvaluateLift
      import ReflectLiftedOperation
      open IsGroupHom
      open ST using (∣_∣₂)

      private
        U : Pointed₀
        U = Unit , tt
        Gap : Pointed₀ → ℕ → Type₀
        Gap C n = (v : fst (H C n)) → v ≡ 0ₕ∙ n
        abstract
          trivial : (d : ℕ) → Gap U d
          trivial d v = sym (Exact.Functor.identity ℤ/2 d U v)
            ∙ Exact.Functor.homotopy ℤ/2 d (idfun∙ U) (const∙ U U) (λ { tt → refl }) v
            ∙ Exact.Functor.constant ℤ/2 d U U v

      module On (D : Pointed₀) (P : Profile) (b u : ℕ) where
        module A = Layer P (suc b) using (L; expression; term; fundamental; module C)
        private
          d = 2 + (b + u)
          c = const∙ D U
          C : Pointed₀
          C = PointedArrow.Cofiber {A = D} {B = U} c

        Gaps : Chain → Type₀
        Gaps [] = Unit
        Gaps (k ∷ l) = Gap D (suc (b + shift P (index k))) × Gaps l

        private
          abstract
            shift-gap : (n : ℕ) → Gap D n → Gap C (suc n)
            shift-gap n empty x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
              ∙ cong (fst L.connecting) (empty v) ∙ pres1 (snd L.connecting) })
              (L.kernel-quotient-image-connecting x (trivial (suc n) _))
              where module L = LES.Sequence c ℤ/2 n

          module Along (z : C →∙ A.L) where
            h = coHomHom∙ {G = ℤ/2} d z
            module N = Move.On {0} {d} {A.L} {C} (Move.pull z d) using (word)
            module R = At.R C using (module Words; embed; faithful)
            module V = AbGroupStr (snd (H C d))

            abstract
              term : (k : Key) → True (good P u k) →
                Gap D (suc (b + shift P (index k))) → fst h (A.term u k) ≡ V.0g
              term (i # w) ok empty = R.faithful d _ _
                (N.word m w (≤-+ˡ {k = 2 + b} bound) (A.fundamental i) d path ≤-refl
                  (A.term u (i # w)) (A.C.actual u (i # w) value)
                 ∙ cong (R.Words.evaluate w)
                   (cong (fst (R.embed m)) (shift-gap _ empty _) ∙ pres1 (snd (R.embed m)))
                 ∙ At.A.unit C w ∙ sym (pres1 (snd (R.embed d))))
                where
                m : ℕ
                m = 2 + (b + shift P i)
                value : shift P i + degree w ≡ u
                value = snd (valid P u (i # w) ok)
                bound : shift P i ≤ u
                bound = subst (shift P i ≤_) value ≤SumLeft
                path : Reduced.output m w ≡ d
                path = Stable.output-degree m w ∙ sym (+-assoc (2 + b) (shift P i) (degree w))
                     ∙ cong (2 + b +_) value

              row : (l : Chain) → True (all (good P u) l) → Gaps l → fst h (A.expression u l) ≡ V.0g
              row [] _ _ = pres1 (snd h)
              row (k ∷ l) ok (x , xs) = pres· (snd h) _ _
                ∙ cong₂ V._+_ (term k (fst e) x) (row l (snd e) xs) ∙ V.+IdL _
                where
                e : True (good P u k) × True (all (good P u) l)
                e = Bool→Type× (good P u k) (all (good P u) l) ok

        module AtMap {X : Pointed₀} (q : X →∙ A.L) where
          module V = EvaluateLift.At q
          private
            w = const∙ U X
            abstract
              adjust : w ∘∙ c ≡ const∙ D X
              adjust = ΣPathP (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))

          abstract
            vanishes : (l : Chain) → True (all (good P u) l) → Gaps l →
              (e : fst (H V.Y (suc (b + u)))) → V.Boundary (suc (b + u)) e (A.expression u l) →
              (v : D →∙ V.Y) → ∣ V.p ∘∙ v ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
              coHomFun∙ (suc (b + u)) v e ≡ 0ₕ∙ _
            vanishes l a g e bd v null = T.rec (ST.squash₂ _ _) (λ t →
              ReflectLiftedOperation.On.reflects q c w v t (suc (b + u)) e _ bd
                (Exact.Functor.constant ℤ/2 _ D U) (Along.row (V.On.evaluate c w v t) l a g))
              (Iso.fun ST.PathIdTrunc₀Iso (null ∙ cong ∣_∣₂ (sym adjust)))

    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
    open import AdamsStage using (Spots; module State)
    open import ThreeCellNormalized using (D; η₆₀; r)
    open import TwentyRelativeDomain using (Q; test)
    open import TwentyRelativeStage using (module M)
    import MooreEtaNuSupport

    import ThreeCellDifference as Diff
    import StableFiberCohomology as Exact

    private
      module A = MooreEtaNuSupport.On η₆₀ r
      module G = SparseObservation.On D Q 40 22 using (module AtMap; Gaps)
      module H₀ = AbGroupStr (snd (H D 63))

      abstract
        gaps : G.Gaps test
        gaps = A.middle , A.A.small 57 (0 , refl) ,
          A.A.small 52 (5 , refl) , A.A.small 52 (5 , refl) ,
          A.A.small 43 (14 , refl) , A.A.small 43 (14 , refl) , tt

    module On (Y : Pointed₀) (c : isConnected 43 (typ Y)) (o : Spots Q 41 Y) where
      module S = State.S Q 41 Y o using (next; projection; q)
      private
        module E = Exact.At 40 S.q (isConnectedSubtr 42 1 c) M.connected using (connected; module Range)
        module V = E.Range ℤ/2 63 (18 , refl) using (δ; module High; boundary)
      up = isConnectedSubtr 40 2 E.connected
      down = isConnectedSubtr 40 3 c

      module Marked (e : fst (H S.next 63)) (bd : fst V.δ e ≡ M.expression 22 test) where
        read : (D →∙ S.next) → fst (H D 63)
        read v = coHomFun∙ 63 v e

        abstract
          vanishes : (v : D →∙ S.next) → ∣ S.projection ∘∙ v ∣₂ ≡ ∣ const∙ _ _ ∣₂ → read v ≡ 0ₕ∙ 63
          vanishes = G.AtMap.vanishes S.q test tt gaps e
            (cong V.High.pull (sym bd) ∙ V.boundary e)

        module Identify (x y : D →∙ S.next) where
          private module A₀ = Diff.At S.next up x y using (module Effect; exists)
          abstract
            same : ∣ S.projection ∘∙ x ∣₂ ≡ ∣ S.projection ∘∙ y ∣₂ → read x ≡ read y
            same q = T.rec (squash₂ _ _) (λ { (v , t) →
              sym (H₀.+IdR _) ∙ cong (read x H₀.+_) (sym (At.red-two D 63 (read y)))
                ∙ H₀.+Assoc _ _ _ ∙ cong (H₀._+ read y)
                  (sym (A₀.Effect.pull v t 63 e) ∙ vanishes v (A₀.Effect.null v t down S.projection q))
                ∙ H₀.+IdL _ }) A₀.exists

        module Compare (x y : D →∙ S.next) where
          private module A₀ = Diff.At S.next up x y using (module Effect; exists)
          module AtDifference (δ : D →∙ Y)
            (diff : Diff.At.Difference Y down (S.projection ∘∙ x) (S.projection ∘∙ y) δ) where
            abstract
              zero : (z : D →∙ S.next) → ∣ S.projection ∘∙ z ∣₂ ≡ ∣ δ ∣₂ → read x ≡ read y →
                read z ≡ 0ₕ∙ 63
              zero z proj agree = T.rec (squash₂ _ _) (λ { (v , t) →
                Identify.same z v (proj ∙ sym (A₀.Effect.compare v t down S.projection δ diff))
                  ∙ A₀.Effect.pull v t 63 e ∙ cong (H₀._+ read y) agree ∙ At.red-two D 63 (read y) }) A₀.exists

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import SuspendedClasses using (pointed)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import AdamsStage using (Spots; module State)
  open import AdamsTerms using (H)
  open import StableProfiles using (P4)
  open import ThreeCellNormalized using (D)
  open import TwentyRelativeDomain using (Q; test)
  open import TwentyRelativeStage using (module M)
  open import TwentyRelativeLetter using (i₄)
  import ThreeCellDifference as Diff
  open ST using (∣_∣₂)

  module Over (X : Pointed₀) (o : Spots P4 41 X)
    (ready : State.Ready P4 41 X o 32)
    (Y : Pointed₀) (r : Spots Q 41 Y) (c : isConnected 43 (typ Y))
    (φ : X →∙ Y) (agrees : (i : M.Idx) → ∣ r i ∘∙ φ ∣₂ ≡ ∣ o (i₄ i) ∣₂) where
    module A = OperationPull.Along X o ready Y r c φ using (module V; module A; module B; square; Square; module Given)
    open Values.On Y c r using (down; module Marked)

    S = A.A.next
    p = A.A.projection
    q = A.B.S.projection
    private module U = AbGroupStr (snd (H D 61))

    module At (x x′ : D →∙ S) (δ : D →∙ Y)
      (diff : Diff.At.Difference Y down (p ∘∙ x) (p ∘∙ x′) δ)
      (y : D →∙ X) (path : ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂) where
      private
        a = r (4 , tt)
        module F = Diff.At.Effect Y down (p ∘∙ x) (p ∘∙ x′) δ diff using (pull)
        abstract
          trivial : (v : D →∙ S) → ∣ a ∘∙ (p ∘∙ v) ∣₂ ≡ 0ₕ∙ 61
          trivial v = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
            (funExt λ z → λ i → snd (fst v z) i (4 , tt)))

      abstract
        middle : ∣ o (4 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 61
        middle = cong (coHomFun∙ 61 y) (sym (agrees (4 , tt)))
          ∙ cong ∣_∣₂ (∘∙-assoc a φ y) ∙ cong (ST.map (a ∘∙_)) path
          ∙ F.pull 61 ∣ a ∣₂ ∙ cong₂ U._+_ (trivial x) (trivial x′) ∙ U.+IdL _

      module Reading (e : fst (H S 63)) (bd : fst A.V.δ e ≡ M.expression 22 test)
        (equal : coHomFun∙ 63 x e ≡ coHomFun∙ 63 x′ e) where
        private
          module G = Marked.Compare.AtDifference e bd x x′ δ diff using (zero)
          module Pick (h : A.Square) where
            module L = A.Given h using (arrow; reads)
            abstract
              square : (z : D →∙ A.B.Y) → q ∘∙ z ≡ y → ∣ p ∘∙ (L.arrow ∘∙ z) ∣₂ ≡ ∣ δ ∣₂
              square z t = pointed (isConnectedSubtr 3 40 c)
                (p ∘∙ (L.arrow ∘∙ z)) (φ ∘∙ (q ∘∙ z)) refl
                ∙ cong ∣_∣₂ (cong (φ ∘∙_) t) ∙ path

              result : (w : A.B.Realization) (z : D →∙ A.B.Y) → q ∘∙ z ≡ y →
                ∣ fst (w (6 , tt)) ∘∙ z ∣₂ ≡ 0ₕ∙ 63
              result w z t = cong (coHomFun∙ 63 z) (sym (L.reads w e bd))
                ∙ Exact.Functor.compose ℤ/2 63 z L.arrow e ∙ G.zero (L.arrow ∘∙ z) (square z t) equal

        abstract
          zero : (w : A.B.Realization) (z : D →∙ A.B.Y) → q ∘∙ z ≡ y →
            ∣ fst (w (6 , tt)) ∘∙ z ∣₂ ≡ 0ₕ∙ 63
          zero w z t = T.rec (ST.squash₂ _ _) (λ h → Pick.result h w z t) (A.square agrees)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import StableTower using (T₁₂; x₃; x₄)
open import TwentyChosenGamma using (D; bottom; γ)
open import KappaNuSquare using (κν²)
open import TwentyRelativeStage using (module M)
import StableTimeline
import KappaNuSquare
import ThreeCellDifference
import TwentyRelativeStage
import TwentyRelativePull
import TwentyRelativeInclusion
import TwentyRelativeOperation

import TwentyGammaDetection
open ST using (∣_∣₂)

module Over (t : T₁₂) (l : Bool) where
  open StableTimeline.Over t using (t₃; t₄; t₅; X₃; X₄; o₃; o₄)
  open TwentyRelativeInclusion.On l X₃ o₃ using (module C; α; φ; formula)
  open TwentyGammaDetection.Over t using (low)
  open KappaNuSquare.Over t using (f₄)
  private
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    module R = TwentyRelativeStage.At l X₃ o₃ ready presented using (Realization; module W)
  connected = R.W.E.connected

  module At (v : R.Realization) where
    module A = TwentyRelativeOperation.Over l X₃ o₃ ready presented v
      using (Observation; module S)
    private
      module P = TwentyRelativePull.Over.At l X₃ o₃ ready presented α φ formula (snd t₄) v using (reads)
      module E = TwentyRelativeEndpoint.Over X₄ o₄ (fst (snd (snd (x₄ t₄))))
        C.next (λ i → fst (v i)) connected φ P.reads using (module At)
    module Read (e : A.Observation) (x x′ : D →∙ A.S.next)
      (equal : coHomFun∙ 63 x (fst e) ≡ coHomFun∙ 63 x′ (fst e)) where
      private
        module Differ (a b : D →∙ C.next) =
          ThreeCellDifference.At C.next (isConnectedSubtr 40 3 connected) a b

      abstract
        separate : (a b δ : D →∙ C.next) →
          ∣ A.S.projection ∘∙ x ∣₂ ≡ ∣ a ∣₂ → ∣ A.S.projection ∘∙ x′ ∣₂ ≡ ∣ b ∣₂ →
          Differ.Difference a b δ → (y : D →∙ X₄) → ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ →
          fst low ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60 → ¬ (fst f₄ (fst (π'∘∙Hom 65 y) γ) ≡ κν²)
        separate a b δ first second diff y path bottom-zero high =
          T.rec2 Empty.isProp⊥ (λ i j → use (subst2 (λ u w → Differ.Difference u w δ)
            (sym i) (sym j) diff)) (Iso.fun ST.PathIdTrunc₀Iso first) (Iso.fun ST.PathIdTrunc₀Iso second)
          where
          module F = TwentyGammaDetection.Over.At t y high
          use : Differ.Difference (A.S.projection ∘∙ x) (A.S.projection ∘∙ x′) δ → Empty.⊥
          use d = T.rec Empty.isProp⊥ (λ { (z , p) → F.reads z p
            (G.Reading.zero (fst e) (snd e) equal (snd t₅) z p) }) (F.lift bottom-zero G.middle)
            where module G = E.At x x′ δ d y path
