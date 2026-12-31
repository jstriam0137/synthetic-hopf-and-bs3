{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenStart where

-- The two Moore extensions which force h₀³h₄ to be spherical.
-- The first controls the kernel at the fourth stage. The second
-- uses the exponent-two result two steps further up.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module MooreKernelDescent where
  -- The obstruction to lifting the bottom of a Moore space with
  -- order two is represented by a double in the next kernel.
  -- If that kernel has at most two values, the double accounts
  -- for all of it. One further lift can then supply order two.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; IsGroupHom; isInIm; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import BinaryTowerLES using (V; module Op)
  import AdamsDoubleReadout as Read
  import SmallKernel
  import MooreObservation
  open IsGroupHom

  module Test {A B C : Group₀} (p : GroupHom B A) (q : GroupHom C B) where
    private module W = Op C using (1g; is-set; twice)
    Trial = T.∥ Σ[ x ∈ fst B ] isInKer p x ×
      ((y : fst C) → W.twice y ≡ W.1g → fst q y ≡ x → isInjective q) ∥₁

    module Across {D E : Group₀} (r : GroupHom D C) (s : GroupHom E D) where
      private
        f = compGroupHom s r
        g = compGroupHom r q
        module U = Op B using (1g; twice)
        module Z = Op D using (twice)

      abstract
        lifts : Trial → SmallKernel.For.Small q →
          ((x : fst B) → isInKer p x → U.twice x ≡ U.1g) →
          ((x : fst B) → isInKer p x → isInIm g x) →
          ((t : fst D) → isInIm s (Z.twice t)) →
          (x : fst C) → isInKer q x → isInIm f x
        lifts test small order reach grow x h = T.rec T.squash₁ (λ { (v , pv , rule) →
          T.rec T.squash₁ (λ { (w , e) → SmallKernel.For.cover q f small (W.twice (fst r w))
            (pres· (snd q) _ _ ∙ cong U.twice e ∙ order v pv)
            (T.map (λ z → fst z , cong (fst r) (snd z) ∙ pres· (snd r) w w) (grow w))
            (λ a → rule (fst r w) a e) x h }) (reach v pv) }) test

    abstract
      conclude : {D : Group₀} (r : GroupHom D C) → Trial →
        ((x : fst B) → isInKer p x → isInIm (compGroupHom r q) x) →
        ((z : fst D) → Op.twice D z ≡ Op.1g D) → isInjective q
      conclude r test reach order x h = T.rec (W.is-set _ _) (λ { (v , pv , rule) →
        T.rec (W.is-set _ _) (λ { (w , e) → rule (fst r w)
          (sym (pres· (snd r) w w) ∙ cong (fst r) (order w) ∙ pres1 (snd r)) e x h })
          (reach v pv) }) test

  module Space (k : ℕ) {X Y Z : Pointed₀} (p : Y →∙ X) (q : Z →∙ Y)
    (b : Y →∙ EM∙ ℤ/2 (3 + k)) (null : b ∘∙ q ≡ const∙ _ _) where
    module A = Read.At k using (twice)
    module N = Read.At (suc k) using (Hit)
    module C = PointedArrow A.twice using (Cofiber; quotient)
    module D = MooreObservation.For k q b null using (module Test)
    P = π'∘∙Hom (suc k) p
    Q = π'∘∙Hom (suc k) q
    Family = T.∥ Σ[ w ∈ (C.Cofiber →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) ×
      (¬ (ST.∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ _)) ∥₁

    abstract
      trial : Family → (N.Hit Y ST.∣ b ∣₂ → isInjective Q) → Test.Trial P Q
      trial family inj = T.map (λ { (w , h , nz) → D.Test.bottom w nz ,
        cong ST.∣_∣₂ (sym (∘∙-assoc p w C.quotient) ∙ cong (_∘∙ C.quotient) h ∙ ΣPathP (refl , sym (rUnit refl))) ,
        λ x t e → inj (D.Test.hit w nz x t e) }) family

private module MooreRow where
  -- Read a leading Sq¹ term on the suspension of a Moore space.
  -- This operation moves a class in one layer to an observation on
  -- the kernel of the preceding projection.

  open import Cubical.Foundations.Pointed
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  open import SteenrodOnClasses using (first)

  private module SuspendedMooreClass where
    -- The bottom class of a suspended mod-two Moore space has
    -- nonzero first square, in the successor-indexed convention.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; +-zero)
    open import Cubical.HITs.Susp.Base using (Susp∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomRed; coHomFun∙)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-standard-suspension)
    import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
    import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
    import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
    import FirstSquare as One

    module At (k : ℕ) where
      module A = Sphere.Initial k
      module C = PointedArrow A.twice
        using (Cofiber; quotient; specified-extension; specified-extension-codomain)
      M = C.Cofiber
      S = Susp∙ (typ M)
      d = 2 + k
      private
        module U (n : ℕ) = LES.Suspension ℤ/2 n
        p : suc (suc d) ≡ suc d + 1
        p = sym (+-suc (suc d) zero ∙ cong suc (+-zero (suc d)))
        module F = Top.Top d using (gen; generator; nonzero)

        lift-class : (x : coHomRed d ℤ/2 M) → coHomFun∙ d C.quotient x ≡ F.generator →
          ¬ (fst (first {S} (suc d)) (fst (U.up d) x) ≡ 0ₕ∙ _)
        lift-class x e z = Moore.At.detects k x (λ q → F.nonzero (sym e ∙ q))
          (U.up-injective (d + 1) {A = M} (sym (SqRed⁺-standard-suspension {A = M} d 1 x)
            ∙ sym (One.standard (suc d) p (fst (U.up d) x))
            ∙ cong (subst (λ n → coHomRed n ℤ/2 S) p) z
            ∙ fromPathP (λ i → 0ₕ∙ (p i))
            ∙ sym (IsGroupHom.pres1 (snd (U.up (d + 1) {A = M})))))

      abstract
        exists : T.∥ Σ[ x ∈ coHomRed (suc d) ℤ/2 S ] ¬ (fst (first {S} (suc d)) x ≡ 0ₕ∙ _) ∥₁
        exists = T.map (λ h → let x = ST.∣ C.specified-extension F.gen h ∣₂
          in fst (U.up d) x , lift-class x (cong ST.∣_∣₂ (C.specified-extension-codomain F.gen h)))
            (Iso.fun ST.PathIdTrunc₀Iso A.coordinate-zero)

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.List using (_∷_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
  import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
  import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Geo

  import ReverseTransgression
  open import SteenrodChains using (Key; Chain; Profile; shift; all)
  open import SteenrodBasisCoverage using (True)
  open import FreeSteenrodLayer using (module Layer)
  import RestrictRow

  module At (k : ℕ) where
    open SuspendedMooreClass.At k using (module A; S; M; exists; d)

    private
      small : (j : ℕ) → j < k → (x : coHomRed (3 + j) ℤ/2 S) → x ≡ 0ₕ∙ (3 + j)
      small j h x = sym (U.up-down x)
        ∙ cong (fst U.up) (Cells.At.vanishes (suc k) (suc k) A.twice j
          (<→≢ (suc-≤-suc (≤-trans h ≤-sucℕ))) (<→≢ (suc-≤-suc (suc-≤-suc h))) (fst U.down x))
        ∙ IsGroupHom.pres1 (snd (U.up {A = M}))
        where module U = LES.Suspension ℤ/2 (2 + j)

    module Row (P : Profile) (b u a : ℕ) (h : a ≤ u) (e : b + a ≡ k) where
      module E = Layer P (2 + b) using (L; expression; term)
      module R = RestrictRow.AtLayer P (suc b) u using (module On; d; test)
      abstract
        leading : (z : S →∙ E.L) (t : Key) (l : Chain) → True (all (R.test a) l) →
          coHomFun∙ R.d z (E.expression u (t ∷ l)) ≡ coHomFun∙ R.d z (E.term u t)
        leading z = R.On.leading a h {S} (λ i j →
          small (b + shift P i) (subst (b + shift P i <_) e (<-+ˡ j))) z

    module Test {X L : Pointed₀} (q : X →∙ L)
      (a : coHomRed (suc d) ℤ/2 L) (b : coHomRed (suc d) ℤ/2 (fiber∙ q))
      (db : coHomRed (2 + d) ℤ/2 L) where
      Y = fiber∙ q
      p : Y →∙ X
      p = fst , refl
      module E = Geo.Evaluation q using (evaluation)
      module D = LES.Sequence p ℤ/2 (suc d) using (connecting)
      Result = T.∥ Σ[ w ∈ (M →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) ×
        (¬ (coHomFun∙ (suc d) w b ≡ 0ₕ∙ _)) ∥₁

      abstract
        realize : coHomFun∙ (2 + d) E.evaluation db ≡ fst D.connecting b →
          ((x : coHomRed (suc d) ℤ/2 S) → T.∥ Σ[ v ∈ (S →∙ L) ] coHomFun∙ (suc d) v a ≡ x ∥₁) →
          ((v : S →∙ L) → coHomFun∙ (2 + d) v db ≡ fst (first {S} (suc d)) (coHomFun∙ (suc d) v a)) →
          Result
        realize bd get rule = T.rec T.squash₁ (λ { (x , nz) → T.map
          (λ { (v , t) → ReverseTransgression.Along.realize q M (suc d) b db bd v
            (λ e → nz (cong (fst (first {S} (suc d))) (sym t) ∙ sym (rule v) ∙ e)) }) (get x) }) exists

open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isPropIsInjective)
open import SteenrodChains using (Key; _#_; Chain)
open import FreeSteenrodLayer using (module Layer)
open import BinaryTowerLES using (V; module Op)
open MooreKernelDescent using (module Space; module Test)
open import StableProfiles
open import StableTower
open import IndexTwoImage using (Wide)
open import FiniteBinaryExtensions using (Two)
import StableTimeline

import SmallKernel
import CoordinateSection
import FirstSquare as One
import FourteenDepth
import FifteenDoubles
import AdamsDoubleReadout as Read

private
  tail : Chain → Chain
  tail [] = []
  tail (_ ∷ z) = z
  module E₂ = Layer P2 43 using (Idx; fundamental)
  module E₃ = Layer P3 42 using (Idx; fundamental)
  module E₄ = Layer P4 41 using (Idx)
  i₂ : E₂.Idx
  i₂ = 7 , tt
  i₃ : E₃.Idx
  i₃ = 6 , tt
  i₄ : E₄.Idx
  i₄ = 4 , tt

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₄; t₃; X₀; module B₂; X₃; o₃; module B₃; module D₃; module R₃′; X₄; o₄; module B₄; module D₄;
     module R₄′; module B₅; module D₅)
  private
    module A = Read.At 59 using (Hit)
    module R = MooreRow.At 58 using (module Row; module Test)
    module K₃ = D₃.Single i₃ tt using (cases; onto)
    module M₃ = Space 58 B₂.S.projection B₃.S.projection (o₃ i₃) (D₃.null i₃) using (Family; trial)
    module N₃ = R.Test B₂.S.q (E₂.fundamental 7) ST.∣ o₃ i₃ ∣₂ (R₃′.boundary i₃) using (realize)
    module T₃ = Test (B₂.proj 59) (B₃.proj 59) using (module Across; Trial)
    module K₄ = D₄.Single i₄ tt using (onto)
    module M₄ = Space 58 B₃.S.projection B₄.S.projection (o₄ i₄) (D₄.null i₄) using (Family; trial)
    module N₄ = R.Test B₃.S.q (E₃.fundamental 6) ST.∣ o₄ i₄ ∣₂ (R₄′.boundary i₄) using (realize)
    module T₄ = Test (B₃.proj 59) (B₄.proj 59) using (Trial; conclude)

    abstract
      family₃ : M₃.Family
      family₃ = N₃.realize (R₃′.incidence (snd t₃) i₃)
        (CoordinateSection.At.realize P2 43 i₂) λ z →
          R.Row.leading P2 41 18 17 (1 , refl) refl z
            (7 # (1 ∷ [])) (tail (R3 6)) tt ∙ One.natural z 61 (E₂.fundamental 7)

      trial₃ : T₃.Trial
      trial₃ = M₃.trial family₃ (T.rec (isPropIsInjective (B₃.proj 59))
        (λ { (v , live) → D₃.injects 59 (K₃.onto ST.∣ v ∣₂ live) }))

      family₄ : M₄.Family
      family₄ = N₄.realize (R₄′.incidence (snd t₄) i₄)
        (CoordinateSection.At.realize P3 42 i₃) λ z →
          R.Row.leading P3 40 19 18 (1 , refl) refl z
            (6 # (1 ∷ [])) (tail (R4 4)) tt ∙ One.natural z 61 (E₃.fundamental 6)

      trial₄ : T₄.Trial
      trial₄ = M₄.trial family₄ (T.rec (isPropIsInjective (B₄.proj 59))
        (λ { (v , live) → D₄.injects 59 (K₄.onto ST.∣ v ∣₂ live) }))

      small : SmallKernel.For.Small (B₃.proj 59)
      small = SmallKernel.AtLayer.small 59 P3 42 X₃ o₃ K₃.cases

  module Given (odd : Op.Odd (V 58 X₀)) (two : Two (V 59 X₀)) (rank : Wide (V 59 X₀)) where
    private
      module D = FourteenDepth.Over.Rank t odd two rank using (reach; two)
      module F = FifteenDoubles.Over t using (a₄; hit₄)
    abstract
      lifts : (x : π' 60 X₄) → isInKer (B₃.proj 59) x →
        isInIm (compGroupHom (B₅.proj 59) (B₄.proj 59)) x
      lifts = T₃.Across.lifts (B₄.proj 59) (B₅.proj 59)
        trial₃ small (B₂.kernel 59) D.reach (D₅.doubled 58)

      injects : isInjective (B₄.proj 59)
      injects = T₄.conclude (B₅.proj 59) trial₄ lifts D.two

      hit : A.Hit X₄ F.a₄
      hit = F.hit₄ (D₄.realizes 59 injects)
