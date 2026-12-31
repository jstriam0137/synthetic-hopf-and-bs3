{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeEighthReading where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module LiftedAxisSphere where
  -- A spherical axis that bounds below a fibre remains null after
  -- adding tracks into an Eilenberg–Mac Lane product of smaller degree.
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.Truncation as Tr
  open import MarkedAdjointBoundary using (boundary; adj; pre; post; consecutive; Σ₊; suspend)

  S = S₊∙ 63
  module Over {Y M : Pointed₀} (r : Y →∙ M) (level : isOfHLevel 65 (typ M)) where
    private
      F = fiber∙ r
      L : typ Y → Type
      L y = fst r y ≡ pt M
      Equal : (b : typ S → typ Y) → Type
      Equal b = (t : (z : typ S) → L (b z)) (z : typ S)
        → _≡_ {A = typ F} (b z , t z) (b (pt S) , t (pt S))
      abstract
        fixed : Equal (λ _ → pt Y)
        fixed t z = cong (pt Y ,_)
          (cong (Tr.rec (isOfHLevelPath' 64 level _ _) t)
            (isContr→isProp (sphereConnected 63) Tr.∣ z ∣ₕ Tr.∣ pt S ∣ₕ))

    abstract
      zero : (h : S →∙ F) → ((z : typ S) → fst (fst h z) ≡ pt Y) → h ≡ const∙ _ _
      zero h p = constantPointed≡ h (funExt λ z → subst Equal (sym (funExt p)) fixed
        (λ a → snd (fst h a)) z ∙ snd h)

  module Along {B L M Z : Pointed₀} (q : B →∙ L) (v : Σ₊ Z →∙ L)
      (r : fiber∙ q →∙ M) (level : isOfHLevel 65 (typ M))
      (axis : Z →∙ fiber∙ r)
      (project : (z : typ Z) → fst (fst axis z) ≡ fst (boundary q) (fst (adj {A = Z} v) z)) where
    abstract
      dies : (i : S →∙ Z) (u : Σ₊ S →∙ B)
        → v ∘∙ suspend i ≡ q ∘∙ u → axis ∘∙ i ≡ const∙ _ _
      dies i u e = Over.zero r level (axis ∘∙ i) (λ z →
        project (fst i z) ∙ cong (fst (boundary q))
          (funExt⁻ (cong fst (pre v i ∙ cong (adj {A = S}) e ∙ post u q)) z)
          ∙ funExt⁻ (cong fst (consecutive q)) (fst (adj {A = S} u) z))

private module ProbeEighthRepresentative where
  -- The suspension of a high-track change on a 63-sphere has
  -- precisely one possible nonzero primary coordinate.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; zero; _+_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import AdamsTerms using (H)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Relation.Nullary using (¬_)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
  open import HopfInvariantOne.Geometry.FiniteEMTower using (EMProduct; Observations)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  open import SteenrodChains using (shift)
  open import StableProfiles using (P3)
  open import TwentyRelativeDomain using (P; coordinates)
  import TwentyRelativeDomain
  open import Cubical.Data.Fin using (Fin)
  open import MarkedAdjointBoundary using (Σ₊; suspend)
  open import ReflectedCoextension using (point)
  open import ProbeUpperAxis using (Z; i₈; p₈)

  S = S₊∙ 63
  T₀ = S₊∙ 64
  L = EMProduct (coordinates P)
  private
    module A = LES.Suspension ℤ/2 63
    d : Fin 10 → ℕ
    d i = 43 + shift P (fst i)
    at : (i : Fin 10) → L →∙ K (d i)
    at i = (λ x → x i) , refl
    abstract
      gap : (n : ℕ) → isConnected (2 + n) (typ T₀)
        → (f : T₀ →∙ K n) → ∣ f ∣₂ ≡ 0ₕ∙ n
      gap n c f = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ y →
        cong (Tr.rec (hLevelEM ℤ/2 n) (fst f))
          (isContr→isProp c Tr.∣ y ∣ₕ Tr.∣ pt T₀ ∣ₕ) ∙ snd f))

      represent : (x : fst (H S 63)) → T.∥ Σ[ i ∈ (S →∙ K 63) ] ∣ i ∣₂ ≡ x ∥₁
      represent = ST.elim (λ z → isProp→isSet T.squash₁) (λ f → T.∣ f , refl ∣₁)

      plane : isConnected 3 (typ L) → (f g : T₀ →∙ L)
        → ((i : Fin 10) → ∣ at i ∘∙ f ∣₂ ≡ ∣ at i ∘∙ g ∣₂) → T.∥ f ≡ g ∥₁
      plane c f g each = T.rec T.squash₁ (λ u → Iso.fun ST.PathIdTrunc₀Iso
        (point c f g (funExt λ y → funExt λ i → funExt⁻ (cong fst (u i)) y)))
        (finite-choice (λ i → at i ∘∙ f ≡ at i ∘∙ g) (λ i → Iso.fun ST.PathIdTrunc₀Iso (each i)))

      small : (n : ℕ) → isConnected (2 + n) (typ T₀)
        → (f g : T₀ →∙ K n) → ∣ f ∣₂ ≡ ∣ g ∣₂
      small n c f g = gap n c f ∙ sym (gap n c g)

  module Over (X : Pointed₀) (o : Observations X (coordinates P3))
      (con : isConnected 3 (typ L))
      (v : Σ₊ Z →∙ L)
      (eight : ∣ at (8 , tt) ∘∙ v ∣₂ ≡ fst (A.up {A = Z}) ∣ p₈ ∣₂)
      (ninth : ∣ at (9 , tt) ∘∙ v ∣₂ ≡ 0ₕ∙ 64)
      (u : T₀ →∙ X) (live : ¬ (∣ o (8 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 64)) where
    module C = TwentyRelativeDomain.On false X o using (module F; B; j)
    ν : T₀ →∙ C.B
    ν = C.j ∘∙ u
    target = C.F.q ∘∙ ν
    private
      y = ∣ o (8 , tt) ∘∙ u ∣₂
      pi = fst (A.down {A = S}) y
      abstract
        nz : ¬ (pi ≡ 0ₕ∙ 63)
        nz p = live (sym (A.up-down {A = S} y)
          ∙ cong (fst (A.up {A = S})) p ∙ pres1 (snd (A.up {A = S})))
        top : ∣ at (8 , tt) ∘∙ target ∣₂ ≡ y
        top = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 64) refl)
        off : ∣ at (9 , tt) ∘∙ target ∣₂ ≡ 0ₕ∙ 64
        off = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = Sq⁺∙ 60 4 ∘∙ (o (5 , tt) ∘∙ u)} (isHomogeneousEM 64) refl)
          ∙ cong (SqRed⁺ 60 4) (gap 60 (isConnectedSubtr 62 3 (sphereConnected 64)) _)
          ∙ pres1 (snd (SqRed⁺Hom 60 4))

      module Pick (i : S →∙ K 63) (r : ∣ i ∣₂ ≡ pi) where
        j = i₈ ∘∙ i
        f = v ∘∙ suspend j
        abstract
          same : (k : Fin 10) → ∣ at k ∘∙ f ∣₂ ≡ ∣ at k ∘∙ target ∣₂
          same (0 , _) = small 46 (isConnectedSubtr 48 17 (sphereConnected 64)) _ _
          same (1 , _) = small 49 (isConnectedSubtr 51 14 (sphereConnected 64)) _ _
          same (2 , _) = small 53 (isConnectedSubtr 55 10 (sphereConnected 64)) _ _
          same (3 , _) = small 54 (isConnectedSubtr 56 9 (sphereConnected 64)) _ _
          same (4 , _) = small 55 (isConnectedSubtr 57 8 (sphereConnected 64)) _ _
          same (5 , _) = small 63 (isConnectedSubtr 65 0 (sphereConnected 64)) _ _
          same (6 , _) = small 61 (isConnectedSubtr 63 2 (sphereConnected 64)) _ _
          same (7 , _) = small 63 (isConnectedSubtr 65 0 (sphereConnected 64)) _ _
          same (8 , tt) = cong ∣_∣₂ (sym (∘∙-assoc (at (8 , tt)) v (suspend j)))
            ∙ cong (coHomFun∙ 64 (suspend j)) eight
            ∙ A.up-natural j ∣ p₈ ∣₂
            ∙ cong (fst (A.up {A = S})) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 63) refl) ∙ r)
            ∙ A.up-down {A = S} y ∙ sym top
          same (9 , tt) = cong ∣_∣₂ (sym (∘∙-assoc (at (9 , tt)) v (suspend j)))
            ∙ cong (coHomFun∙ 64 (suspend j)) ninth ∙ pres1 (snd (coHomHom∙ 64 (suspend j))) ∙ sym off

    abstract
      exists : T.∥ Σ[ i ∈ (S →∙ K 63) ] (¬ (∣ i ∣₂ ≡ 0ₕ∙ 63)) × (v ∘∙ suspend (i₈ ∘∙ i) ≡ target) ∥₁
      exists = T.rec T.squash₁ (λ { (i , r) → T.map
        (λ p → i , (λ e → nz (sym r ∙ e)) , p) (plane con _ target (Pick.same i r)) })
        (represent pi)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
import TwentyRelativeDomain
open import ProbeUpperAxis using (Z; i₈; p₈; p₅; p₆; p₇; module I)
open import TwentyRelativeColumn using (module E)
import ProbeUpperIncidence

private module U = ProbeUpperIncidence.On Z (I.s ∘∙ p₅) p₆ p₇ p₈
module A = LES.Suspension ℤ/2 63

private
  abstract
    eight : coHomFun∙ 64 U.v (E.fundamental 8) ≡ fst (A.up {A = Z}) ∣ p₈ ∣₂
    eight = cong (coHomFun∙ 64 U.v) (E.reads (8 , tt))
       ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 64) refl)
       ∙ cup-suspension-standard 63 ∣ p₈ ∣₂
    ninth : coHomFun∙ 64 U.v (E.fundamental 9) ≡ 0ₕ∙ 64
    ninth = cong (coHomFun∙ 64 U.v) (E.reads (9 , tt))
       ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 64) refl)
       ∙ cup-suspension-standard 63 (∣ const∙ Z (K 63) ∣₂)
       ∙ pres1 (snd (A.up {A = Z}))

S = S₊∙ 63
module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module C = TwentyRelativeDomain.On false X o
  module Axis = U.Along C.F.q using (j)
  Hit : Type
  Hit = T.∥ Σ[ u ∈ (S₊∙ 64 →∙ X) ] ¬ (∣ o (8 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 64) ∥₁

  module At-map {M : Pointed₀} (r : C.next →∙ M)
      (level : isOfHLevel 65 (typ M)) (axis : Z →∙ fiber∙ r)
      (projects : (z : typ Z) → fst (fst axis z) ≡ fst Axis.j z) where
    private
      module L = LiftedAxisSphere.Along {Z = Z} C.F.q U.v r level axis projects using (dies)
      module R (u : S₊∙ 64 →∙ X) (p : ¬ (∣ o (8 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 64)) =
        ProbeEighthRepresentative.Over X o (isConnectedSubtr 3 41 E.connected) U.v
          (cong (coHomFun∙ 64 U.v) (sym (E.reads (8 , tt))) ∙ eight)
          (cong (coHomFun∙ 64 U.v) (sym (E.reads (9 , tt))) ∙ ninth) u p
    Selection : Type
    Selection = Σ[ i ∈ (S →∙ K 63) ] (¬ (∣ i ∣₂ ≡ 0ₕ∙ 63)) × (axis ∘∙ (i₈ ∘∙ i) ≡ const∙ _ _)
    abstract
      obtain : Hit → T.∥ Selection ∥₁
      obtain = T.rec T.squash₁ λ { (u , p) → T.map
        (λ { (i , live , h) → i , live , L.dies (i₈ ∘∙ i) (R.ν u p) h }) (R.exists u p) }
      vanish : (x : Selection) (a : fst (H (fiber∙ r) 63))
        → coHomFun∙ 63 (fst x) (coHomFun∙ 63 i₈ (coHomFun∙ 63 axis a)) ≡ 0ₕ∙ 63
      vanish (i , live , h) a = Functor.compose ℤ/2 63 i i₈ (coHomFun∙ 63 axis a)
        ∙ Functor.compose ℤ/2 63 (i₈ ∘∙ i) axis a ∙ cong (λ z → coHomFun∙ 63 z a) h
        ∙ Functor.constant ℤ/2 63 S (fiber∙ r) a
