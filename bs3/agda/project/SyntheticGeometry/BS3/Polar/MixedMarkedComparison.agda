{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.MixedMarkedComparison where

-- The two physical mixed charts are compared as complete marked maps.
-- The quarter-turn is an actual isotopy, including its fixed normal rays.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.EndpointMarks as Ends
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.JoinMaps as Maps
import SyntheticGeometry.BS3.Polar.FlagQuarterTurn as Quarter
import SyntheticGeometry.BS3.Polar.CanonicalMarkedCharts as Canonical
import SyntheticGeometry.BS3.Polar.SwitchedMarkedChart as Switch
import SyntheticGeometry.BS3.Polar.OrientedChart as Oriented
import SyntheticGeometry.BS3.Physical.MixedAngularCharts as Physical

private
  variable A A′ U : Type₀

identity : {X : Type₀} (src : Bool → X) → M.Hom src src
identity src = idEquiv _ , λ _ → refl

left-unit : {X Y : Type₀} {src : Bool → X} {dst : Bool → Y}
  (f : M.Hom src dst) → M.compose (identity src) f ≡ f
left-unit f = M.functions _ _ (λ _ → refl) (λ _ → refl)

right-unit : {X Y : Type₀} {src : Bool → X} {dst : Bool → Y}
  (f : M.Hom src dst) → M.compose f (identity dst) ≡ f
right-unit f = M.functions _ _ (λ _ → refl)
  (λ b → sym (lUnit (f .snd b)) ∙ rUnit (f .snd b))

Raw : Type₀ → Type₀ → Type₀
Raw A U = J.join A (J.join Bool U)
raw-normal : Bool → Raw A U
raw-normal b = J.inr (J.inl b)
Common : Type₀ → Type₀ → Type₀
Common A U = J.join Bool (J.join A U)
common-normal : Bool → Common A U
common-normal = J.inl

twist : M.Hom (raw-normal {A = A} {U = U}) common-normal
twist = Maps.twist , λ _ → refl

outer : A ≃ A′ → M.Hom (raw-normal {A = A} {U = U}) (raw-normal {A = A′})
outer e = Maps.map-equiv e (idEquiv _) , λ _ → refl

common : A ≃ A′ → M.Hom (common-normal {A = A} {U = U}) (common-normal {A = A′})
common e = Maps.map-equiv (idEquiv Bool) (Maps.map-equiv e (idEquiv _)) , λ _ → refl

private
  nested-id : (x : J.join A (J.join Bool U))
    → J.join→ (λ a → a) (J.join→ (λ b → b) (λ u → u)) x ≡ x
  nested-id (J.inl a) = refl
  nested-id (J.inr z) = cong J.inr (Maps.map-id z)
  nested-id (J.push a z i) j = J.push a (Maps.map-id z j) i

  nested-common-id : (x : Common A U)
    → J.join→ (λ b → b) (J.join→ (λ a → a) (λ u → u)) x ≡ x
  nested-common-id (J.inl b) = refl
  nested-common-id (J.inr z) = cong J.inr (Maps.map-id z)
  nested-common-id (J.push b z i) j = J.push b (Maps.map-id z j) i

outer-id : outer {A = A} {U = U} (idEquiv A) ≡ identity raw-normal
outer-id = M.functions _ _ Maps.map-id (λ _ → sym (rUnit refl))

common-id : common {A = A} {U = U} (idEquiv A) ≡ identity common-normal
common-id = M.functions _ _ nested-common-id (λ _ → sym (rUnit refl))

twist-outer : (e : A ≃ A′)
  → M.compose (outer {U = U} e) twist ≡ M.compose twist (common e)
twist-outer {A′ = A′} {U = U} = EquivJ
  (λ A e → M.compose (outer {U = U} e) twist ≡ M.compose twist (common e))
  (cong (λ h → M.compose h twist) outer-id ∙ left-unit twist
    ∙ sym (right-unit twist)
    ∙ cong (M.compose twist) (sym common-id))

axis : {A U A′ : Type₀} (e : U ≃ A′)
  → M.Hom (raw-normal {A = A} {U = U}) (common-normal {A = A} {U = A′})
axis {A = A} {U = U} e =
  compEquiv (Maps.map-equiv (idEquiv A) (idEquiv (J.join Bool U)))
    (compEquiv Maps.twist (Maps.map-equiv (idEquiv Bool) (Maps.map-equiv (idEquiv A) e))) ,
  λ _ → refl

diagonal : M.Hom (raw-normal {A = A} {U = U}) (common-normal {A = U} {U = A})
diagonal {A = A} {U = U} =
  compEquiv (Maps.map-equiv (idEquiv A) (idEquiv (J.join Bool U)))
    (compEquiv Maps.twist
      (Maps.map-equiv (idEquiv Bool) (isoToEquiv (J.join-comm {A = A} {B = U})))) ,
  λ _ → refl

axis-map : {A U A′ : Type₀} (e : U ≃ A′) (x : Raw A U)
  → axis e .fst .fst x ≡ Physical.Axis.chart {N = Bool} {A = A} e (λ z → z) x
axis-map e x = refl

diagonal-map : (x : Raw A U)
  → diagonal .fst .fst x ≡ Physical.Diagonal.chart {N = Bool} {A = U} {D = A} (λ z → z) x
diagonal-map x = refl

relabel : {A U A′ : Type₀} (e : U ≃ A′)
  → M.Hom (raw-normal {A = A} {U = U}) (raw-normal {A = A} {U = A′})
relabel {A = A} e = Maps.map-equiv (idEquiv A) (Maps.map-equiv (idEquiv Bool) e) , λ _ → refl

relabel-id : relabel {A = A} {U = U} (idEquiv U) ≡ identity raw-normal
relabel-id = M.functions _ _ nested-id (λ _ → sym (rUnit refl))

module Same (T : TwoPointSets) where
  V = T .fst
  module Q = Quarter.Construction T
    using (quarter-turn; normal-turn; normal-isotopy)

  comm : M.Hom (common-normal {A = V} {U = V}) common-normal
  comm = Maps.map-equiv (idEquiv Bool) (isoToEquiv J.join-comm) , λ _ → refl

  private
    axis-compose : axis {A = V} (idEquiv V) ≡ M.compose twist (common (idEquiv V))
    axis-compose = M.functions _ _
      (λ x → cong (common (idEquiv V) .fst .fst ∘ Maps.twist .fst) (Maps.map-id x))
      (λ _ → sym (lUnit (refl ∙ refl)) ∙ sym (rUnit refl))

    axis-twist : axis {A = V} (idEquiv V) ≡ twist
    axis-twist = axis-compose ∙ cong (M.compose twist) common-id ∙ right-unit twist

    diagonal-twist : diagonal {A = V} {U = V} ≡ M.compose twist comm
    diagonal-twist = M.functions _ _
      (λ x → cong (comm .fst .fst ∘ Maps.twist .fst) (Maps.map-id x))
      (λ _ → sym (lUnit (refl ∙ refl)) ∙ sym (rUnit refl))

    quarter-after-comm : (z : J.join V V)
      → Q.quarter-turn .fst (J.join-commFun z)
        ≡ J.join→ (polar-swap T .fst) (λ v → v) z
    quarter-after-comm (J.inl v) = refl
    quarter-after-comm (J.inr v) = refl
    quarter-after-comm (J.push v w i) = refl

    turn-after-comm : (x : Common V V)
      → Q.normal-turn .fst (comm .fst .fst x) ≡ common (polar-swap T) .fst .fst x
    turn-after-comm (J.inl b) = refl
    turn-after-comm (J.inr z) = cong J.inr (quarter-after-comm z)
    turn-after-comm (J.push b z i) j = J.push b (quarter-after-comm z j) i

    comm-flip : comm ≡ common (polar-swap T)
    comm-flip = M.functions _ _
      (λ x → Q.normal-isotopy (comm .fst .fst x) ∙ turn-after-comm x)
      (λ _ → sym (rUnit (refl ∙ refl)) ∙ sym (rUnit refl))

  swap-axis : M.compose (outer (polar-swap T)) (axis {A = V} (idEquiv V))
    ≡ diagonal {A = V} {U = V}
  swap-axis = cong (M.compose (outer (polar-swap T))) axis-twist
    ∙ twist-outer (polar-swap T)
    ∙ cong (M.compose twist) (sym comm-flip)
    ∙ sym diagonal-twist

  raw-comparison : {X : Type₀} {src : Bool → X}
    (f g : M.Hom src (raw-normal {A = V} {U = V}))
    → M.compose f (axis (idEquiv V)) ≡ M.compose g diagonal
    → f ≡ M.compose g (outer (polar-swap T))
  raw-comparison f g h = M.postcompose-injective (axis (idEquiv V))
    (h ∙ cong (M.compose g) (sym swap-axis)
      ∙ sym (M.associative g (outer (polar-swap T)) (axis (idEquiv V))))

  module C = Canonical.Construction T (polar-swap T)
    using (index; post; module From)

  private
    switch-post : M.Hom (raw-normal {A = V} {U = V}) (Ends.endpoint C.index)
    switch-post = Switch.Geometry.switched raw-normal (C.index , C.post) .snd

    swap-post : M.compose (outer (polar-swap T)) C.post ≡ switch-post
    swap-post = M.functions _ _ commute (λ { true → refl ; false → refl })
      where
      commute : (x : Raw V V)
        → C.post .fst .fst (outer (polar-swap T) .fst .fst x)
          ≡ switch-post .fst .fst x
      commute (J.inl v) = refl
      commute (J.inr z) = refl
      commute (J.push v z i) = refl

  canonical-switch : {X : Type₀} (src : Bool → X)
    (g : M.Hom src (raw-normal {A = V} {U = V}))
    → C.From.marked src (M.compose g (outer (polar-swap T)))
      ≡ Switch.Geometry.switched src (C.From.marked src g)
  canonical-switch src g = cong include
    (M.associative g (outer (polar-swap T)) C.post
      ∙ cong (M.compose g) swap-post ∙ finish)
    where
    include : M.Hom src (Ends.endpoint C.index) → Switch.Geometry.Maps src
    include h = C.index , h
    sw = Oriented.switch-poles (Ends.base C.index) .fst
    beta : (b : Bool)
      → refl ∙ cong sw (cong (C.post .fst .fst) (g .snd b) ∙ C.post .snd b)
        ≡ cong sw (cong (C.post .fst .fst) (g .snd b)) ∙ cong sw (C.post .snd b)
    beta b = sym (lUnit (cong sw (cong (C.post .fst .fst) (g .snd b) ∙ C.post .snd b)))
      ∙ congFunct sw (cong (C.post .fst .fst) (g .snd b)) (C.post .snd b)
    finish : M.compose g switch-post
      ≡ Switch.Geometry.switched src (C.From.marked src g) .snd
    finish = M.functions _ _ (λ _ → refl) (λ { true → beta true ; false → beta false })

  comparison : {X : Type₀} (src : Bool → X)
    (f g : M.Hom src (raw-normal {A = V} {U = V}))
    → M.compose f (axis (idEquiv V)) ≡ M.compose g diagonal
    → C.From.marked src f
      ≡ Switch.Geometry.switched src
        (C.From.marked src (M.compose g (relabel (idEquiv V))))
  comparison src f g h = cong (C.From.marked src) (raw-comparison f g h)
    ∙ canonical-switch src g
    ∙ cong (Switch.Geometry.switched src ∘ C.From.marked src)
      (sym (cong (M.compose g) relabel-id ∙ right-unit g))

canonical : (T : TwoPointSets) {X : Type₀} (src : Bool → X)
  → M.Hom src (raw-normal {A = T .fst} {U = T .fst})
  → Switch.Geometry.Maps src
canonical T = Canonical.Construction.From.marked T (polar-swap T)

Comparison : (T U : TwoPointSets) → T .fst ≃ U .fst → Type₁
Comparison T U e = {X : Type₀} (src : Bool → X)
  (f : M.Hom src (raw-normal {A = T .fst} {U = T .fst}))
  (g : M.Hom src (raw-normal {A = U .fst} {U = T .fst}))
  → M.compose f (axis e) ≡ M.compose g diagonal
  → canonical T src f ≡ Switch.Geometry.switched src
      (canonical U src (M.compose g (relabel e)))

-- Equivalence induction includes the orientation relabelling and the
-- complete endpoint-mark index.  Only the locality witness is a mere
-- proposition; none of the geometric paths is replaced by one.
compare : (T U : TwoPointSets) (e : T .fst ≃ U .fst) → Comparison T U e
compare (V , local) U e = EquivJ
  (λ V e → (local : PT.∥ V ≃ Bool ∥₁) → Comparison (V , local) U e)
  (λ local → subst (λ h → Comparison (U .fst , h) U (idEquiv (U .fst)))
    (PT.squash₁ (U .snd) local) (Same.comparison U)) e local
