{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeTestColumn where

-- Evaluate an actual third column. Equality of the calibrated
-- pairs on the smaller test suffices to compare their measurements.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module R43IntegralClosed where
  -- Every degree-54 class on K(ℤ,47) is killed by the first square.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Nat using (_+_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import AdamsTerms using (H)
  open import BinarySubspace using (Subspace; has)
  import BinarySubspace as Bin
  open IsGroupHom

  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import PointwiseAdemNormalForm using (adem)
  open import PointwiseAdem using (add; E)

  open import TowerProbeComparison using (module I)
  open import ProbeR43Letters using (u′; v′)
  import R43IntegralSpan

  private
    P : Subspace (H I.Z 54)
    P = Bin.kernelOf {V = H I.Z 55} (SqRed⁺Hom 54 1)
    abstract
      sq-1-7-47 : (x : E 47) → Sq⁺ 54 1 (Sq⁺ 47 7 x) ≡ 0ₖ 55
      sq-1-7-47 = adem 47 1 7 tt
      sq-1-5-49 : (x : E 49) → Sq⁺ 54 1 (Sq⁺ 49 5 x) ≡ 0ₖ 55
      sq-1-5-49 = adem 49 1 5 tt

      left : has P u′
      left = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ x → sq-1-7-47 (fst I.s x)))
      right : has P v′
      right = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ x → sq-1-5-49 (Sq⁺ 47 2 (fst I.s x))))

  abstract
    closed : (x : fst (H I.Z 54)) → SqRed⁺ 54 1 x ≡ 0ₕ∙ 55
    closed = R43IntegralSpan.Degree54.all P left right

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels

private module EMTrackOnColumn where
  -- Change the operation presenting a column by any path between
  -- representatives. If the character kills pullbacks from its source,
  -- the resulting mark is independent of that path.
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import AdamsTerms using (H)
  open import EMTrackTest using (module At; module F)
  import EMTrackMark as Marks
  import EMTrackPrepend

  module On (k : ℕ) {X Y : Pointed₀} (χ : AbGroupHom (H X (suc k)) Scalars)
      (f g : typ Y → At.D.B k) where
    module A = At k using (module D)

    open Marks.Over k X using (join; origin)
    module R = Marks.Over.AtTest k X χ using (Null; level)
    open EMTrackPrepend.On k X χ using (prepend)
    Route = A.D.On.Track Y f g
    module At-map (v : X →∙ Y) (kill : (x : fst (H Y (suc k))) → fst χ (coHomFun∙ (suc k) v x) ≡ false)
        (m : R.Null (λ x → f (fst v x))) where
      private
        a b : typ X → A.D.B
        a x = f (fst v x)
        b x = g (fst v x)
        module S = A.D.On X using (Track; after)
      act : Route → R.Null b
      act u = prepend (λ x → u (fst v x)) m

      abstract
        same : (p q : Route) → act p ≡ act q
        same p q = Σ≡Prop (λ _ → isProp× T.squash₁ (isPropΠ2 λ _ _ → F.is-set _ _)) (funExt each)
          where
          u w : S.Track a b
          u x = p (fst v x)
          w x = q (fst v x)
          each : (s : S.Track b origin) → fst (act p) s ≡ fst (act q) s
          each s = snd (snd m) (join u s) (join w s)
            ∙ cong (F._+ fst (act q) s) (cong (fst χ) (S.after u w s
              ∙ A.D.natural v (λ y → A.D.δ (p y) (q y))) ∙ kill (A.D.On.difference Y p q)) ∙ F.+IdL _

      column : T.∥ Route ∥₁ → R.Null b
      column = T.rec→Set (R.level b origin) act same
      abstract
        computes : (e : T.∥ Route ∥₁) (u : Route) (n : S.Track b origin) →
          fst (column e) n ≡ fst m (λ x → u (fst v x) ∙ n x)
        computes e u n = cong (λ z → fst (column z) n) (T.squash₁ e T.∣ u ∣₁)

private module ProbeCalibratedTrack where
  -- The low invariant of a section is a map to a single fibre.
  -- Keep its two entries together. Equality here transports the
  -- Boolean reading even when both the map and its track change.

  private module PointedFibreObservation where
    -- If the base of a fibre is 3-connected, the component of a
    -- free map into the fibre controls any set-valued reading whose
    -- auxiliary data are a pointing of its projection and a proposition.
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPathP; isConnectedPath)
    open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

    module On (W M : Pointed₀) (c : isConnected 3 (typ M)) (Y : Type) (π : Y → typ M)
        (P : (W →∙ M) → Type) (prop : (u : W →∙ M) → isProp (P u)) where
      Base : (typ W → Y) → Type
      Base p = π (p (pt W)) ≡ pt M
      point : (p : typ W → Y) → Base p → (W →∙ M)
      point p e = (λ w → π (p w)) , e
      Data : Type
      Data = Σ[ p ∈ (typ W → Y) ] Σ[ e ∈ Base p ] P (point p e)
      abstract
        same : {B : Type} → isSet B → (read : Data → B) →
          (u v : Data) → ((w : typ W) → fst u w ≡ fst v w) → read u ≡ read v
        same s read (p , e , a) (q , f , b) h =
          T.rec (s (read (p , e , a)) (read (q , f , b))) run lift-base
          where
          lift-base : T.∥ (PathP (λ i → Base (funExt h i)) e f) ∥₁
          lift-base = inhabited (isConnectedPathP 1 {A = λ i → Base (funExt h i)}
            (isConnectedPath 2 c (π (q (pt W))) (pt M)) e f)
          run : (PathP (λ i → Base (funExt h i)) e f) → read (p , e , a) ≡ read (q , f , b)
          run r = cong read (λ i → funExt h i , r i , along i)
            where
            along : PathP (λ i → P (point (funExt h i) (r i))) a b
            along = isProp→PathP (λ i → prop (point (funExt h i) (r i))) a b

  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import EMTrackTest using (module At; module F)
  open IsGroupHom
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)

  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import ProbeRotationColumns using (M; value)
  open import SuspendedProjectiveClass using (K)
  open import ProbeWideMark using (W)

  import ProbeRotationCalibration as Cal

  private
    abstract
      connected : isConnected 3 (typ M)
      connected = connected-sigma 3 (isConnectedSubtr 3 50 (isConnectedEM {G' = ℤ/2} 52))
        (λ _ → connected-sigma 3 (isConnectedSubtr 3 51 (isConnectedEM {G' = ℤ/2} 53))
          (λ _ → isConnectedSubtr 3 52 (isConnectedEM {G' = ℤ/2} 54)))
      level-M : isOfHLevel 61 (typ M)
      level-M = isOfHLevel× {A = typ (K 52)} {B = typ (K 53) × typ (K 54)} 61 (isOfHLevelPlus 7 (hLevelEM ℤ/2 52))
        (isOfHLevel× {A = typ (K 53)} {B = typ (K 54)} 61 (isOfHLevelPlus 6 (hLevelEM ℤ/2 53))
          (isOfHLevelPlus 5 (hLevelEM ℤ/2 54)))

  module On (z : M →∙ K 60) (column : ∣ z ∣₂ ≡ value) where
    Total : Type
    Total = Σ[ m ∈ typ M ] fst z m ≡ pt (K 60)
    abstract
      level : isOfHLevel 61 Total
      level = isOfHLevelΣ {A = typ M} {B = λ m → fst z m ≡ pt (K 60)} 61 level-M
        (λ m → isOfHLevelPath' {A = typ (K 60)} 61 (hLevelEM ℤ/2 60) (fst z m) (pt (K 60)))
    module Obs = PointedFibreObservation.On W M connected Total fst Cal.Tame Cal.property
      using (Base; Data; point; same)
    open Obs public using (Base; point; Data)
    read : Data → Bool
    read (p , e , a) = fst (Cal.On.column (point p e) a z column) (λ w → snd (p w))
    abstract
      same : (u v : Data) → ((w : typ W) → fst u w ≡ fst v w) → read u ≡ read v
      same = Obs.same F.is-set read

private module ProbeTestCalibration where
  -- Remove the two invisible directions, preserving the homotopy
  -- class of the graph on the smaller test.

  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import AdamsTerms using (H)
  open import SuspendedProjectiveClass using (K)
  open import EMTrackTest using (module At; module F)
  open import Cubical.Foundations.Isomorphism using (Iso)
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
  open import ProbeRotationColumns using (expression)
  open import ProbeWideMark using (W; character)
  open import ProbeProjectiveRestriction using (a; W′; restrict)
  open import ProbeProjectiveSignals using (parameter)
  open import ProbeProjectiveLow using (gap54)
  open import R43TestTranslation using (eval; sq)
  open import R43FoldClasses using (module D)
  import R43TestTranslation as Tr
  import R43FoldClasses
  import EMTestFibre

  open import TowerProbeComparison using (module I)
  open import TowerProbeTests using (module FirstTest)

  private module ProbeTestMove where
    -- Produce a coherent change of the fourth coordinate for the
    -- representative chosen by the integral retraction.
    import EMTrackComponents

    module A = EMTestFibre.On 58 restrict eval
    module T₀ = Tr.On restrict using (adjust; move)
    open A using (Map; End; Move; Seen)
    open T₀ using (adjust)

    j : W′ →∙ FirstTest.X
    j = (λ y → snd (fst y)) , refl

    module By (z : I.Z →∙ K 54) where
      d = fst (z ∘∙ parameter)
      H₀ = (x : typ I.Z) → sq (fst z x) ≡ sq (0ₖ 54)
      Q = (x : typ FirstTest.X) → fst z (fst a x) ≡ 0ₖ 54
      private
        abstract
          first : T.∥ H₀ ∥₁
          first = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso
            (R43IntegralClosed.closed ∣ z ∣₂ ∙ sym (IsGroupHom.pres1 (snd (SqRed⁺Hom {A = I.Z} 54 1)))))
          second : T.∥ Q ∥₁
          second = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso (gap54 ∣ z ∘∙ a ∣₂))
          match : (p : H₀) (q : Q) → T.∥ ((x : typ FirstTest.X) → p (fst a x) ≡ cong sq (q x)) ∥₁
          match p q = T.map funExt⁻ (EMTrackComponents.At.complete ℤ/2 53 FirstTest.X
            (λ x → p (fst a x)) (λ x → cong sq (q x)) (gap54 _))
      abstract
        move : (u : Map) → T.∥ Move (adjust u d) u ∥₁
        move u = T.rec T.squash₁ (λ p → T.rec T.squash₁
          (λ q → T.map (λ e → T₀.move u d (λ x → p (fst parameter x)) (λ y → q (fst j y))
            (λ y → e (fst j y))) (match p q)) second) first

  import EMTrackMark as Marks
  import ProbeProjectiveCanonical as Normal
  import ProbeR43NormalForm

  module A = EMTestFibre.On 58 restrict eval
  module T₀ = Tr.On restrict using (adjust)
  open A using (Map; End; Move; Seen)
  open T₀ using (adjust)

  open import ProbeTestNormalized using (Choice; select; compare; Ready; first; last)

  open A.With character using (module R)
  open Marks.Over 58 W using (join)
  open IsGroupHom

  private
    module B = AbGroupStr (snd (H W 55))
    module For (u : Map) (t : Ready u) (z : I.Z →∙ K 54) where
      module C = ProbeTestMove.By z using (d; move)
      v = adjust u C.d
      abstract
        total : last v ≡ last u +ₕ∙ Normal.image ∣ z ∣₂
        total = R43FoldClasses.On.In.plus W 53 (λ w → snd (u w)) C.d
          ∙ cong (last u +ₕ∙_) (D.pointed 53 W (z ∘∙ parameter))

        fixed : SqRed⁺ 54 1 (last v) ≡ SqRed⁺ 54 1 (last u)
        fixed = cong (SqRed⁺ 54 1) total
          ∙ pres· (snd (SqRed⁺Hom 54 1)) (last u) (Normal.image ∣ z ∣₂)
          ∙ cong (SqRed⁺ 54 1 (last u) +ₕ∙_) (sym (SqRed⁺-natural 54 1 parameter ∣ z ∣₂)
            ∙ cong (coHomFun∙ 55 parameter) (R43IntegralClosed.closed ∣ z ∣₂)
            ∙ pres1 (snd (coHomHom∙ 55 parameter))) ∙ B.+IdR _

        high : expression {W} (first v) (last v) ≡ 0ₕ∙ 60
        high = cong (λ x → SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (first u))) +ₕ∙
          (SqRed⁺ 55 5 x +ₕ∙ SqRed⁺ 53 7 (first u))) fixed ∙ fst (snd t)

        witness : Normal.ClearAt (first u) (last u +ₕ∙ Normal.image ∣ z ∣₂) → T.∥ Choice u ∥₁
        witness e = T.map step (C.move u)
          where
          step : Move v u → Choice u
          step m = v , ((fst t , high , T.map (λ n w → fst m w ∙ n w) (snd (snd t))) ,
            subst (Normal.ClearAt (first u)) (sym total) e) , m

    abstract
      choose : (u : Map) → Ready u → T.∥ Choice u ∥₁
      choose u t = ST.elim {A = I.Z →∙ K 54} {B = λ z → Normal.ClearAt (first u) (last u +ₕ∙ Normal.image z) →
          T.∥ Choice u ∥₁} (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          (For.witness u t) (fst picked) (snd picked)
        where
        picked : Σ[ z ∈ Normal.Z ] Normal.ClearAt (first u) (last u +ₕ∙ Normal.image z)
        picked = Normal.At-map.adjust (first u) (last u)
          (ProbeR43NormalForm.canonical (first u) (last u) (fst (snd t)))

  mark : (u : Map) → Ready u → R.Null (A.base u)
  mark u t = select u (choose u t)
  abstract
    same : (u v : Map) (s : Ready u) (t : Ready v) (p : End u) (q : End v) → Seen u v p q →
      fst (mark u s) p ≡ fst (mark v t) q
    same u v s t = compare u v (choose u s) (choose v t)

open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import SuspendedProjectiveClass using (K)
open import EMTrackTest using (module At; module F)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import ProbeRotationColumns using (M; entry; expression; value)
open import ProbeWideMark using (W; character)
open import ProbeProjectiveRestriction using (a; W′; restrict)
open import R43TestTranslation using (eval)
open import R43FoldClasses using (module D)
import R43TestTranslation as Tr
import R43FoldClasses
import EMTestFibre
import ProbeProjectiveCanonical as Normal
open import TowerProbeComparison using (module I)
open import TowerProbeTests using (module FirstTest)

private module A = EMTestFibre.On 58 restrict eval using (module With; End; Map; Move; Seen; Total)
private module T₀ = Tr.On restrict using (adjust)
open A using (Map)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import ProbeRotationMeasuredPath using (operation; represents)
open import ProbeRotationCalibration using (Tame)
open import ProbeTestNormalized using (Ready)
private module Test = ProbeTestCalibration using (mark; same)

open A.With character using (module R)
point : (W →∙ M) → Map
point v w = snd (fst v w)
private
  abstract
    ready : (v : W →∙ M) → Tame v → Ready (point v)
    ready v t = (cong (SqRed⁺ 53 2) (D.pointed 52 W x) ∙ fst t) ,
      (cong₂ (expression {W}) (D.pointed 52 W x) (D.pointed 53 W y)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ fst (snd t)) ,
      T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso
        (cong (coHomFun∙ 60 v) represents ∙ fst (snd t)))
      where
      x : W →∙ K 53
      x = entry 3 ∘∙ v
      y : W →∙ K 54
      y = entry 4 ∘∙ v
module On (z : M →∙ K 60) (column : ∣ z ∣₂ ≡ value) where
  module V = ProbeCalibratedTrack.On z column using (Total; level; Data)
  open V public
  private
    module C = EMTrackOnColumn.On 58 {W} {M} character (fst operation) (fst z) using (Route; module At-map)
    abstract
      possible : T.∥ C.Route ∥₁
      possible = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso (represents ∙ sym column))
    module S (v : W →∙ M) (t : Tame v) =
      C.At-map v (snd (snd t)) (Test.mark (point v) (ready v t)) using (column; computes)
    graph : C.Route → Total → A.Total
    graph s (m , p) = snd m , s m ∙ p
  mark : (v : W →∙ M) → Tame v → R.Null (fst (z ∘∙ v))
  mark v t = S.column v t possible
  read : Data → Bool
  read (g , e , a₀) = fst (mark ((λ w → fst (g w)) , e) a₀) (λ w → snd (g w))
  abstract
    same : (u v : Data) → ((y : typ W′) → fst u (fst restrict y) ≡ fst v (fst restrict y)) →
      read u ≡ read v
    same (g , e , t) (h , j , b₀) p = T.rec (F.is-set _ _) (λ s →
      S.computes u t possible s (λ w → snd (g w))
      ∙ Test.same (point u) (point v) (ready u t) (ready v b₀)
        (λ w → snd (graph s (g w))) (λ w → snd (graph s (h w))) (λ y → cong (graph s) (p y))
      ∙ sym (S.computes v b₀ possible s (λ w → snd (h w)))) possible
      where
      u v : W →∙ M
      u = (λ w → fst (g w)) , e
      v = (λ w → fst (h w)) , j
