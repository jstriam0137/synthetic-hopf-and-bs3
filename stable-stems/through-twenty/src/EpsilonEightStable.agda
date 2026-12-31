{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonEightStable where

-- A specified null component for the evaluation of ε₃ and any
-- extension of ν₁₁ over η₁₄ on a spherical coextension. The two
-- adjacent terms controlling the cofiber ambiguity die on S²⁵.

open import Cubical.Foundations.Prelude

private module EpsilonEightAmbiguity where
  -- The suspension on the twelfth diagonal from S⁵ has even image.
  -- This supplies the divisibility input to the cofiber comparison.

  private module EpsilonEightExtension where
    -- A change of the homotopy on the suspended η-cofiber is invisible
    -- after evaluating on the coextension and stabilizing. Its bottom
    -- is divisible by two on S⁶. Subtract an extension across η of a
    -- half followed by degree two. The remaining term factors through
    -- the top S²⁰ and therefore vanishes stably.

    open import Cubical.Foundations.Pointed

    private module StableCofiberReading where
      -- Evaluation of a fourth suspension on a spherical coextension.
      -- If every top-cell term dies after the indicated homomorphism,
      -- the composite depends only on the restriction to the bottom.
      open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
      open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
      open import Cubical.Data.Nat.Base using (ℕ; suc)
      open import Cubical.Data.Fin.Base using (Fin)
      open import Cubical.Data.FinSet.Base using (isFinSet)
      open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
      open import Cubical.HITs.Sn.Base using (S₊∙)
      import Cubical.HITs.SetTruncation as ST
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.Homotopy.Loopspace using (Ω)
      open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
      open import Cubical.Algebra.Group.Exact using (ker∈im)
      open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
      open import SuspendedCofiber using (module Additivity; module Exactness)
      open SuspendedCofiber.Adjunction
      import Puppe
      open ST using (∣_∣₂)

      module At {m n : ℕ} {B : Pointed₀} {G : Group₀} (d : S₊∙ (suc m) →∙ B)
        (Y : Pointed₀) (h : GroupHom (π'Gr (4 Cubical.Data.Nat.Base.+ n) Y) G)
        (β : S₊∙ (suc n) →∙ PointedArrow.Cofiber d) where
        module C = PointedArrow d
        p = connecting∙ (fst d)
        private
          module L = Puppe.Loops (loops 3 Y)
          module V = Exactness.Compare {Y = loops 3 Y} d
          j = C.quotient
          a = adj 4 {C.Cofiber} {Y}
          read = compGroupHom (L.pull β)
            (compGroupHom (Additivity.start n (loops 3 Y)) (compGroupHom (Additivity.raise 4 n Y) h))

          abstract
            value : (f : C.Cofiber →∙ loops 4 Y) →
              fst read ∣ f ∣₂ ≡ fst h ∣ Iso.fun a f ∘∙ up∙ 4 β ∣₂
            value f = cong (fst h) (cong ∣_∣₂ (natural 4 {S₊∙ (suc n)} {C.Cofiber} {Y} f β))

        module Using (kill : (u : up 4 (S₊∙ (suc (suc m))) →∙ Y) →
          isInKer h ∣ (u ∘∙ up∙ 4 p) ∘∙ up∙ 4 β ∣₂) where
          private
            abstract
              trivial : (x : fst (L.H (S₊∙ (suc (suc m))))) → isInKer read (fst V.P.collapse x)
              trivial = ST.elim (λ _ → isProp→isSet (GroupStr.is-set (snd G) _ _))
                (λ u → value (u ∘∙ p)
                  ∙ cong (fst h) (cong ∣_∣₂ (cong (_∘∙ up∙ 4 β)
                    (natural 4 {C.Cofiber} {S₊∙ (suc (suc m))} {Y} u p))) ∙ kill _)
          abstract
            compare : (f g : up 4 C.Cofiber →∙ Y) →
              ∣ f ∘∙ up∙ 4 j ∣₂ ≡ ∣ g ∘∙ up∙ 4 j ∣₂ →
              fst h ∣ f ∘∙ up∙ 4 β ∣₂ ≡ fst h ∣ g ∘∙ up∙ 4 β ∣₂
            compare f g q = sym (eval f)
              ∙ V.same read trivial ∣ Iso.inv a f ∣₂ ∣ Iso.inv a g ∣₂
                (cong ∣_∣₂ (sym (lower-natural 4 {B} {C.Cofiber} {Y} f j)) ∙
                 cong (ST.map (Iso.inv (adj 4 {B} {Y}))) q ∙
                 cong ∣_∣₂ (lower-natural 4 {B} {C.Cofiber} {Y} g j))
              ∙ eval g
              where
              eval : (u : up 4 C.Cofiber →∙ Y) →
                fst read ∣ Iso.inv a u ∣₂ ≡ fst h ∣ u ∘∙ up∙ 4 β ∣₂
              eval u = value (Iso.inv a u) ∙ cong (fst h) (cong ∣_∣₂
                (cong (_∘∙ up∙ 4 β) (Iso.sec a u)))

    private module StableZeroComposite where
      -- A product vanishes once its left factor vanishes, with one
      -- suspension available for the additivity of precomposition.
      open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
      open import Cubical.HITs.SetTruncation using (∣_∣₂)
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
      open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
      open import SuspensionComposition using (S; iterate; raise; module Post)
      open import ReadSuspensions using (on-map)
      import StemSeven.EtaPre as Pre

      abstract
        kills : (a b d k : ℕ) (f : S b →∙ S d) → isInKer (iterate b d (suc k)) ∣ f ∣₂ →
          (g : S a →∙ S b) → isInKer (iterate a d (suc k)) ∣ f ∘∙ g ∣₂
        kills a b d k f z g = Post.natural a b d f (suc k) ∣ g ∣₂
          ∙ cong (fst (π'∘∙Hom (suc k + a) (raise b d (suc k) f))) (on-map a b (suc k) g)
          ∙ cong (fst pre) (sym (on-map b d (suc k) f) ∙ z)
          ∙ IsGroupHom.pres1 (snd pre)
          where
          pre : GroupHom (π'Gr (suc k + b) (S (suc k + d))) (π'Gr (suc k + a) (S (suc k + d)))
          pre = Pre.With.At.by (raise a b k g) (S (suc k + d))

    open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (≃-×; _×_)
    open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Period)
    open import SuspendedCofiber using (module Adjunction)
    open Adjunction using (up∙; up∙-composition; up)
    open import SuspendedEtaChain using (η₃)
    open import StableStems.Range using (module Stem)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import JoinInterchange using (normalize-many)
    open ST using (∣_∣₂)
    open IsGroupHom

    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import Cubical.Data.Sum.Base as Sum using ()
    open import SuspendedCofiber using (module Extension)
    open import SuspendedClasses using (normalize)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import SuspensionThrough using (split)
    import IndexedSuspensions as I

    module Zero = StableZeroComposite
    import EtaDoubleNull
    d = Stem.suspend 1 η₃ 11
    module C = PointedArrow d
    A = π'Gr 16 (S₊∙ 5)
    B = π'Gr 17 (S₊∙ 6)
    E₅ = iterate 16 4 1

    private
      module X = Extension.On.At d 4 (S₊∙ 18)
      a = degree 17 2
      j = C.quotient
      p = connecting∙ (fst d)
      h = iterate 22 5 19

      abstract
        extending : X.Extension a
        extending = X.extend a (cong ∣_∣₂
          (cong (a ∘∙_) (normalize-many 14 13 4 d) ∙ EtaDoubleNull.target 15))

    module Along
      (twelve : (x : π' 18 (S₊∙ 6)) → isInKer (iterate 17 5 19) x)
      (fourteen : (x : π' 20 (S₊∙ 6)) → isInKer (iterate 19 5 19) x)
      (divisible : (x : fst A) → Σ[ y ∈ fst B ] pos 2 ℤ[ B ]· y ≡ fst E₅ x)
      (β : S₊∙ 19 →∙ C.Cofiber) where
      private
        module V = StableCofiberReading.At d (S₊∙ 6) h β

        abstract
          through : (u : S₊∙ 20 →∙ S₊∙ 6) →
            isInKer h ∣ (u ∘∙ up∙ 4 p) ∘∙ up∙ 4 β ∣₂
          through u = cong (fst h) (cong ∣_∣₂ (∘∙-assoc u (up∙ 4 p) (up∙ 4 β)))
            ∙ Zero.kills 22 19 5 18 u (fourteen ∣ u ∣₂) (up∙ 4 p ∘∙ up∙ 4 β)

          covers : (f : up 4 C.Cofiber →∙ S₊∙ 6) (y : fst B) →
            pos 2 ℤ[ B ]· y ≡ ∣ f ∘∙ up∙ 4 j ∣₂ → isInKer h ∣ f ∘∙ up∙ 4 β ∣₂
          covers f = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
            (λ v t → T.rec (ST.squash₂ _ _) (λ { (r , s) →
              V.Using.compare through f (v ∘∙ r)
                (sym t ∙ sym (source-degree 17 2 v) ∙ cong (fst (π'∘∙Hom 17 v)) (sym s)
                  ∙ cong ∣_∣₂ (sym (∘∙-assoc v r (up∙ 4 j))))
              ∙ cong (fst h) (cong ∣_∣₂ (∘∙-assoc v r (up∙ 4 β)))
              ∙ Zero.kills 22 17 5 18 v (twelve ∣ v ∣₂) (r ∘∙ up∙ 4 β) }) extending)

      abstract
        ambiguity : (g : up 3 C.Cofiber →∙ S₊∙ 5) →
          isInKer (iterate 21 4 20) ∣ g ∘∙ up∙ 3 β ∣₂
        ambiguity g = let y , t = divisible ∣ g ∘∙ up∙ 3 j ∣₂
          in I.Classes.unpack 41 24 _ _ (split 21 4 1 19 ∣ g ∘∙ up∙ 3 β ∣₂)
            ∙ cong (fst h) (cong ∣_∣₂ (sym (normalize 21 (g ∘∙ up∙ 3 β))
              ∙ up∙-composition 1 g (up∙ 3 β)))
            ∙ covers (up∙ 1 g) y (t ∙ cong ∣_∣₂ (sym (normalize 16 (g ∘∙ up∙ 3 j))
              ∙ up∙-composition 1 g (up∙ 3 j)))

  open import Cubical.Data.Sum.Base as Sum using ()
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import TwelfthSixChart using (generator)
  open import TwelfthFifthImage using (values)
  open EpsilonEightExtension using (A; B; E₅)
  module Extend = EpsilonEightExtension
  import SixLowStableZero as Die

  private
    abstract
      halve : (z : fst B) (x : fst B) → (x ≡ 1π' 18) Sum.⊎ (x ≡ pos 120 ℤ[ B ]· z) →
        Σ[ y ∈ fst B ] pos 2 ℤ[ B ]· y ≡ x
      halve _ _ (Sum.inl t) = 1π' 18 , rUnitℤ· B (pos 2) ∙ sym t
      halve z _ (Sum.inr t) = pos 60 ℤ[ B ]· z , sym (multiply B z 2 60) ∙ sym t

      divisible : (x : fst A) → Σ[ y ∈ fst B ] pos 2 ℤ[ B ]· y ≡ fst E₅ x
      divisible x = halve generator (fst E₅ x) (values x)

  module Along = Extend.Along Die.twelve Die.fourteen divisible

private module SuspendedTopNull where
  -- A choice of stable null component for the top-cell map determines
  -- one for the entire evaluation as soon as the track ambiguity of
  -- evaluating the suspended cofiber dies.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
  open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun; suspFunConst)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open ST using (∣_∣₂; ∥_∥₂)

  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import NullComponents using (Null)
  open import SuspendedCofiber using (module Adjunction)
  open Adjunction using (up; up∙; up∙-composition)
  open import SuspensionComposition using (iterate)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  import IndexedSuspensions as I
  import TrackReadout
  import StableTrackComparison as Tracks

  abstract
    point : (k : ℕ) {X Y : Pointed₀} → up∙ k (const∙ X Y) ≡ const∙ _ _
    point zero = refl
    point (suc k) {X} {Y} = cong (up∙ 1) (point k {X} {Y}) ∙ (λ i → suspFunConst (pt (up k Y)) i , refl)

    lift-null : (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) → ∥ Null f ∥₂ → ∥ Null (up∙ k f) ∥₂
    lift-null k {X} {Y} f = ST.map λ p → cong (up∙ k) p ∙ point k {X} {Y}

    pull-null : (k : ℕ) {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) →
      ∥ Null (up∙ k f) ∥₂ → ∥ Null (up∙ k (f ∘∙ g)) ∥₂
    pull-null k f g = ST.map λ p → up∙-composition k f g ∙ cong (_∘∙ up∙ k g) p ∙ ΣPathP (refl , sym (rUnit refl))

  module At (d : S₊∙ 15 →∙ S₊∙ 14) (β : S₊∙ 19 →∙ PointedArrow.Cofiber d) where
    module C = PointedArrow d
    p = connecting∙ (fst d)
    Kill = (g : up 3 C.Cofiber →∙ S₊∙ 5) →
      isInKer (iterate 21 4 20) ∣ g ∘∙ up∙ 3 β ∣₂
    private
      module R = Tracks.At 19 4 (up∙ 1 β) 10 (idfun∙ (S₊∙ 25))
      module X = TrackReadout.At 20 4

      abstract
        detected : Kill → R.Condition
        detected z u = X.ident 20 _ ∙ I.Classes.unpack 41 24 _ _
          (X.read 20 ∣ u ∘∙ up∙ 3 β ∣₂) ∙ z u

    module Given (kill : Kill) where
      abstract
        chosen : (f : up 2 C.Cofiber →∙ S₊∙ 5) (v : S₊∙ 18 →∙ S₊∙ 5) →
          ∣ v ∘∙ up∙ 2 p ∣₂ ≡ ∣ f ∣₂ → ∥ Null (up∙ 11 v) ∥₂ →
          ∥ Null (up∙ 20 (f ∘∙ up∙ 2 β)) ∥₂
        chosen f v e o = T.rec→Set ST.squash₂ (λ r → join ∣ cong R.act r ∣₂)
          (λ r s → cong join (R.Given.same (detected kill) r s)) (Iso.fun ST.PathIdTrunc₀Iso e)
          where
          ref : ∥ Null (up∙ 20 ((v ∘∙ up∙ 2 p) ∘∙ up∙ 2 β)) ∥₂
          ref = pull-null 20 (v ∘∙ up∙ 2 p) (up∙ 2 β)
            (pull-null 20 v (up∙ 2 p) (lift-null 9 (up∙ 11 v) o))
          join : ∥ R.act (v ∘∙ up∙ 2 p) ≡ R.act f ∥₂ → ∥ Null (up∙ 20 (f ∘∙ up∙ 2 β)) ∥₂
          join a = ST.rec2 ST.squash₂ (λ q t → ∣ sym (∘∙-idʳ (up∙ 20 (f ∘∙ up∙ 2 β))) ∙ sym q
            ∙ ∘∙-idʳ (up∙ 20 ((v ∘∙ up∙ 2 p) ∘∙ up∙ 2 β)) ∙ t ∣₂) a ref

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedCofiber using (module Adjunction)
open Adjunction using (up∙; up∙-composition; up)
open import LowProducts using (ν; η)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom
open ST using (∥_∥₂)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import NullComponents using (Null)
open import EpsilonEightTop using (module C; d; E)
open import SuspendedClasses using (normalize)
import FifthBoundaryBinary as Lower
import EpsilonEightTop as Lift
module Control = EpsilonEightAmbiguity
module Select = SuspendedTopNull
import ThirteenFive as A
import ThirteenSixNull as Six
import ThirteenSixImage as Image

module For (e : S₊∙ 11 →∙ S₊∙ 3) (t : C.Cofiber →∙ S₊∙ 11)
    (r : t ∘∙ C.quotient ≡ ν 6) (β : S₊∙ 19 →∙ C.Cofiber) where
  private
    module Top = Lift.For e t r
    module Nulls = Select.At.Given d β (Control.Along.ambiguity β)
    E₅ = Lower.E₅
    f = E e ∘∙ up∙ 2 t
    g = e ∘∙ (t ∘∙ β)
    F = up∙ 20 (f ∘∙ up∙ 2 β)
    Goal = ∥ Null F ∥₂

    abstract
      form : Image.Form (fst E₅ Top.chosen)
      form = subst Image.Form (sym (homPresℤ· E₅ Top.unscaled (pos 3)))
        (Image.triple (fst E₅ Top.unscaled))

      get : (x : fst A.A) → x ≡ Top.chosen → Goal
      get = ST.elim (λ _ → isSetΠ λ _ → ST.squash₂) lifting
        where
        lifting : (v : S₊∙ 18 →∙ S₊∙ 5) → ∣ v ∣₂ ≡ Top.chosen → Goal
        lifting v p = Nulls.chosen f v (Top.represents v p)
          (Six.choose (up∙ 1 v) (subst Image.Form
            (sym (cong ∣_∣₂ (normalize 17 v) ∙ cong (fst E₅) p)) form))

      compare : up∙ 2 g ≡ f ∘∙ up∙ 2 β
      compare = up∙-composition 2 e (t ∘∙ β) ∙ cong₂ _∘∙_ (normalize-many 10 2 2 e)
        (up∙-composition 2 t β) ∙ sym (∘∙-assoc (E e) (up∙ 2 t) (up∙ 2 β))

  abstract
    chosen : ∥ Null (up∙ 22 g) ∥₂
    chosen = ST.map (cong (up∙ 20) compare ∙_) (get Top.chosen refl)
