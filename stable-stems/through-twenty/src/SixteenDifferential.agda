{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenDifferential where

-- The Sq² extension obstructs survival of the degree-62 reading
-- at stage six. The deeper image injects across stage four.

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T

private module HiddenExtension where
  -- An obstruction on a two-cell complex can force a differential.
  -- A spherical hit would contract a known nonzero kernel one degree
  -- above the attaching map. The secondary observation on X excludes
  -- the only possible obstruction to extending an alleged lift.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_<_; <→≢)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
  import AdamsDoubleReadout as Read
  import MooreObservation
  open ST using (∣_∣₂)
  open IsGroupHom

  module At (k l : ℕ) (g : S₊∙ (2 + l) →∙ S₊∙ (2 + k)) {W X Y Z : Pointed₀}
    (p : X →∙ W) (q : Y →∙ X) (r : Z →∙ Y)
    (b : X →∙ EM∙ ℤ/2 (3 + l)) (null : b ∘∙ q ≡ const∙ _ _)
    (a : Z →∙ EM∙ ℤ/2 (2 + l)) where
    module C = PointedArrow g using (Cofiber; quotient; quotient-null)
    module J = MooreObservation.Cell k l g q b null using (module Test)
    P = π'∘∙Hom (suc k) p
    Q = π'∘∙Hom (suc k) q
    R = π'∘∙Hom (suc k) r
    Q′ = π'∘∙Hom (suc l) q
    R′ = π'∘∙Hom (suc l) r
    A = π'∘∙Hom (suc l) a

    Cancel = (z : π' (2 + l) Z) → isInKer Q′ (fst R′ z) → isInKer A z → isInKer R′ z
    Family = T.∥ Σ[ w ∈ (C.Cofiber →∙ X) ] (p ∘∙ w ≡ const∙ _ _) ×
      (¬ (∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ _)) ∥₁
    Missing = T.∥ Σ[ x ∈ π' (2 + k) X ] isInKer P x × (¬ isInIm (compGroupHom R Q) x) ∥₁

    module Test (lt : (2 + k) < (2 + l)) (cancel : Cancel) (miss : ¬ Read.At.Hit (suc l) X ∣ b ∣₂) where
      private
        observe : (u : S₊∙ (2 + k) →∙ Z) → isInKer A ∣ u ∘∙ g ∣₂
        observe u = cong ∣_∣₂ (sym (∘∙-assoc a u g))
          ∙ cong (fst f) (Initial.Initial.other-degree (suc k) (suc l)
            (λ e → <→≢ lt (sym e)) ∣ a ∘∙ u ∣₂) ∙ pres1 (snd f)
          where f = coHomHom∙ {G = ℤ/2} (2 + l) g

        module On (w : C.Cofiber →∙ X) (live : ¬ (∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ _)) where
          module V = J.Test w live using (bottom; extension)

          order : (u : S₊∙ (2 + k) →∙ Z) → ∣ q ∘∙ (r ∘∙ u) ∣₂ ≡ V.bottom →
            ∣ (r ∘∙ u) ∘∙ g ∣₂ ≡ 1π' (2 + l)
          order u eq = cong ∣_∣₂ (∘∙-assoc r u g) ∙ cancel ∣ u ∘∙ g ∣₂
            (cong ∣_∣₂ (cong (q ∘∙_) (sym (∘∙-assoc r u g)) ∙ sym (∘∙-assoc q (r ∘∙ u) g))
              ∙ cong (ST.map (_∘∙ g)) eq
              ∙ cong ∣_∣₂ (∘∙-assoc w C.quotient g ∙ cong (w ∘∙_) C.quotient-null ∙ snd (post∘∙ _ w)))
            (observe u)

          impossible : (z : π' (2 + k) Z) → fst Q (fst R z) ≡ V.bottom → Empty.⊥
          impossible = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥))
            λ u e → miss (V.extension (r ∘∙ u) (order u e) e)

      abstract
        obstruction : Family → Missing
        obstruction = T.map λ { (w , h , nz) → J.Test.bottom w nz ,
          cong ∣_∣₂ (sym (∘∙-assoc p w C.quotient) ∙ cong (_∘∙ C.quotient) h ∙ ΣPathP (refl , sym (rUnit refl))) ,
          T.rec Empty.isProp⊥ (λ v → On.impossible w nz (fst v) (snd v)) }

private module MissingLift where
  -- An element missing a composite image cuts down that image.
  -- If it belongs to a kernel of size at most two, quotienting by the
  -- kernel preserves the image, and its own lifts force a nonzero read.
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; IsGroupHom; isInIm; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import DyadicPowers using (module Op)
  open import SmallKernel using (module Pair; module For)
  open IsGroupHom

  module At {A B C D : Group₀} (p : GroupHom B A) (q : GroupHom C B) (r : GroupHom D C) where
    module X = Op B using (is-set)
    f = compGroupHom r q
    Missing = T.∥ Σ[ x ∈ fst B ] isInKer p x × (¬ isInIm f x) ∥₁

    abstract
      cancel : For.Small p → Missing → (z : fst D) → isInKer p (fst f z) → isInKer f z
      cancel s h z e = T.rec (X.is-set _ _) (λ { (v , t , nz) →
        T.rec (X.is-set _ _) (decide v nz) (s _ _ e t) }) h
        where
        decide : (v : fst B) → ¬ isInIm f v → Pair.Few B (fst f z) v → isInKer f z
        decide v nz (inl a) = a
        decide v nz (inr (inl a)) = Empty.rec (nz T.∣ Op.1g D , pres1 (snd f) ∙ sym a ∣₁)
        decide v nz (inr (inr a)) = Empty.rec (nz T.∣ z , a ∣₁)

      detect : {G : Group₀} (a : GroupHom C G) → isSurjective q →
        ((x : fst C) → isInKer a x → isInIm r x) → Missing →
        T.∥ Σ[ x ∈ fst C ] isInKer p (fst q x) × (¬ isInKer a x) ∥₁
      detect a onto exact = T.rec T.squash₁ λ { (v , e , miss) →
        T.map (λ { (x , h) → x , cong (fst p) h ∙ e ,
          λ z → miss (T.map (λ w → fst w , cong (fst q) (snd w) ∙ h) (exact x z)) }) (onto v) }

private module SixteenCone where
  -- The Sq² on the degree-63 observation in d(R5,7) turns the
  -- suspended cone of η into a stem-16 class over stage four.

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW

  private module ConeTransgression where
    -- Read a Steenrod differential on the suspension of a two-cell
    -- cofiber, then transgress it back to the original cofiber.
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Nat.Order using (_≤_; ≤-suc)
    open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
    open import Cubical.HITs.Pushout using (cofib∙)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
    import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Bounded
    import HopfInvariantOne.Geometry.SuspensionCofiber as SC
    import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
    import HopfReader
    import ReverseTransgression

    module At (j k r : ℕ) (f : S₊∙ (suc k) →∙ S₊∙ (suc j)) (h : r ≤ suc j) where
      d = suc j
      n = suc k
      M = cofib∙ (fst f)
      S = Susp∙ (typ M)
      g : S₊∙ (suc n) →∙ S₊∙ (suc d)
      g = suspFun∙ (fst f)
      N = cofib∙ (fst g)
      eq : N ≡ S
      eq = ua∙ (fst (SC.Construction.equivalence (fst f))) (snd (SC.Construction.equivalence (fst f)))
      module H = HopfReader.At (suc d) r (suc n) g using (module Test)
      module Test {X L : Pointed₀} (q : X →∙ L)
        (a : coHomRed (suc d) ℤ/2 L) (b : coHomRed (suc n) ℤ/2 (fiber∙ q)) (db : coHomRed (suc (suc n)) ℤ/2 L) where
        Y = fiber∙ q
        p : Y →∙ X
        p = fst , refl
        Result = T.∥ Σ[ w ∈ (M →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) ×
          (¬ (coHomFun∙ (suc n) w b ≡ 0ₕ∙ _)) ∥₁
        module A = H.Test q a b db using (Boundary; Restriction)
        private
          Hit : Pointed₀ → Type
          Hit P = Σ[ v ∈ (P →∙ L) ] ¬ (coHomFun∙ (suc (suc n)) v db ≡ 0ₕ∙ _)

        abstract
          realize : A.Boundary → A.Restriction → SqW.Witness M d r h →
            ((x : coHomRed (suc d) ℤ/2 N) → T.∥ Σ[ v ∈ (N →∙ L) ] coHomFun∙ (suc d) v a ≡ x ∥₁) →
            Result
          realize bd restrict w get = T.map (λ { (v , t) →
            let u = subst Hit eq (v , (λ e → Bounded.At.detects N (suc d) r (≤-suc h) z
                  (cong (Sq.SqRed⁺ (suc d) r) (sym t) ∙ restrict v e)))
            in ReverseTransgression.Along.realize q M (suc n) b db bd (fst u) (snd u) }) (get (fst z))
            where
            z : SqW.Witness N (suc d) r (≤-suc h)
            z = SqW.suspend-attachment (fst f) d r h (≤-suc h) w

  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat.Order using (_≤_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import FreeSteenrodLayer using (module Layer)
  open import StableTower
  open import StableProfiles
  import StableTimeline

  import CoordinateSection
  import HopfRow

  module Over (t : T₁₂) (η : S₊∙ 63 →∙ S₊∙ 62) (h : 2 ≤ 62) where
    open StableTimeline.Over t using (t₅; X₄; o₄; module B₄; X₅; o₅; module R₅′)
    module C = PointedArrow η using (Cofiber)
    private
      module A = ConeTransgression.At 61 62 2 η h using (module Test; g)
      module E = Layer P4 41 using (fundamental)
      module D = A.Test B₄.S.q (E.fundamental 5) ST.∣ o₅ (7 , tt) ∣₂ (R₅′.boundary (7 , tt))
        using (realize)

    abstract
      family : SqW.Witness C.Cofiber 62 2 h →
        T.∥ Σ[ w ∈ (C.Cofiber →∙ X₅) ] (B₄.S.projection ∘∙ w ≡ const∙ _ _) ×
          (¬ (ST.∣ o₅ (7 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ _)) ∥₁
      family z = D.realize (R₅′.incidence (snd t₅) (7 , tt))
        (HopfRow.Step.AtMap.Given.restrict P4 40 X₄ o₄ (5 , tt) 23 2 (R5 7)
          A.g ST.∣ o₅ (7 , tt) ∣₂ (0 , refl) refl tt refl (R₅′.incidence (snd t₅) (7 , tt)))
        z (CoordinateSection.At.realize P4 41 (5 , tt))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
open import StableTower
open import StableProfiles
import StableTimeline
import SmallKernel

import SixteenKernel

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₄; o₄; module B₄; module D₄; o₅; module B₅; module C₅; module D₅; X₆; module B₆; module C₆;
     X₇; o₇)
  module A = SixteenKernel.Over t
  module M = MissingLift.At (B₄.proj 61) (B₅.proj 61) (B₆.proj 61)
  module L = C₆.Axis (5 , tt) using (r; kernel)
  module S (η : S₊∙ 63 →∙ S₊∙ 62) (h : 2 ≤ 62) where
    module C = PointedArrow η
    private
      module J = HiddenExtension.At 60 61 η B₄.S.projection B₅.S.projection B₆.S.projection
        (o₅ (7 , tt)) (D₅.null (7 , tt)) (o₇ (4 , tt)) using (module Test)

    abstract
      obstruction : A.Source → SqW.Witness C.Cofiber 62 2 h → M.Missing
      obstruction s z = J.Test.obstruction (0 , refl) (A.cancel s)
        (λ hit → A.fails s (T.rec (isPropIsInjective _) (λ { (v , live) →
          D₅.injects 62 (A.I₅.onto ST.∣ v ∣₂ live) }) hit))
        (SixteenCone.Over.family t η h z)

  abstract
    cancel : M.Missing → (z : π' 62 X₇) → isInKer (B₄.proj 61) (fst M.f z) → isInKer M.f z
    cancel = M.cancel (SmallKernel.AtLayer.small 61 P4 41 X₄ o₄
      (D₄.Single.cases (5 , tt) tt))

    detect : M.Missing → T.∥ Σ[ x ∈ π' 62 X₆ ]
      isInKer (B₄.proj 61) (fst (B₅.proj 61) x) × (¬ isInKer L.r x) ∥₁
    detect = M.detect L.r (C₅.all 61 tt) (L.kernel tt)
