{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyChosenGamma where

-- A marked coextension γ : S⁶⁶ → S⁶⁰ ∪₂ e⁶¹ ∪_η̃ e⁶³.
-- The secondary observation distinguishes the two possible values.
-- The left extension over this complex is a separate choice.

open import Cubical.Foundations.Prelude

private module FourthSquareObservation where
  -- The secondary operation is oriented intrinsically by suspended RP∞.
  -- The output is a chosen cohomology class, with no truncation on the choice.

  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import AdemSquareDomain using (reference)
  open import AdemReference using (Expansion)
  open import NormalizedFourthSquare using (Class; Boundary; Selected; module With)
  import RepresentedSteenrodBasis

  private
    module B = RepresentedSteenrodBasis.At 59 7 (52 , refl) using (module Class; inverse; onto)

    abstract
      expansion : Expansion
      expansion w = B.inverse w , λ X x → cong (coHomFun∙ 67 x) (sym (B.onto w))
        ∙ B.Class.formula x ∣ x ∣₂ refl (B.inverse w)

  abstract
    chosen : Selected
    chosen = With.selected expansion

    unique : isProp Selected
    unique = With.unique expansion

  operation : Class
  operation = fst chosen

  boundary : Boundary operation
  boundary = fst (snd chosen)

  normalized : coHomFun∙ 67 reference operation ≡ 0ₕ∙ 67
  normalized = snd (snd chosen)

private module ThreeCellSelector where
  -- Removing the indeterminacy of the ν coextension. The relation
  -- Sq⁴ Sq⁴ compares the two choices before any extension by κ.

  open import Cubical.Foundations.Pointed

  private module BinaryCoextensionChoice where
    -- Select a coextension whenever its ambiguity is covered by C₂
    -- and a binary observation distinguishes the two possible values.

    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.HITs.Sn.Base using (S₊∙)

    private module CoextensionVariation where
      -- The possible classes of a coextension form exactly one coset of the
      -- bottom inclusion. Both translating and reading back a difference
      -- retain the actual input homotopies until the final equality.

      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Foundations.GroupoidLaws using (lCancel; assoc; lUnit; rUnit)
      open import Cubical.Data.Sigma using (ΣPathP)
      open import Cubical.HITs.Susp.Base using (suspFun∙)
      open import Cubical.HITs.SetTruncation using (∣_∣₂)
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
      open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
      import ConeRecovery
      import TodaIndeterminacy

      module At {m n : ℕ} {B : Pointed₀} (g : S₊∙ (suc n) →∙ B)
        (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
        module C = PointedArrow g using (Cofiber; quotient)
        module A = TodaIndeterminacy.Spheres C.quotient g h
        open A.Triple public using (Right; coextension)
        X = π'Gr (suc m) C.Cofiber
        module G = GroupStr (snd X)
        put = π'∘∙Hom (suc m) C.quotient

        value : Right → fst X
        value q = ∣ coextension q ∣₂

        private
          recover = ConeRecovery.For.recover g (idfun∙ _) C.quotient (∘∙-idʳ C.quotient)
          p = fst recover

          abstract
            clear : (q : Right) → value q ≡ A.K.value (p , q)
            clear q = cong ∣_∣₂ (sym (∘∙-idʳ (coextension q))
              ∙ cong (_∘∙ coextension q) (sym (snd recover))) ∙ A.compare p q

            drop : A.L.map (sym p ∙ p) ∘∙ suspFun∙ (fst h) ≡ const∙ _ _
            drop = cong (_∘∙ suspFun∙ (fst h)) (cong A.L.map (lCancel p) ∙ A.L.unit)
              ∙ ΣPathP (refl , sym (rUnit refl))

        difference : (q q′ : Right) → S₊∙ (suc (suc m)) →∙ B
        difference q q′ = A.R.map (sym q ∙ q′)

        abstract
          read : (q q′ : Right) → value q′ ≡ value q G.· fst put ∣ difference q q′ ∣₂
          read q q′ = clear q′ ∙ cong ∣_∣₂ (A.difference p p q q′)
            ∙ cong₂ G._·_ (cong ∣_∣₂ drop)
              (cong (G._· fst put ∣ difference q q′ ∣₂) (sym (clear q))) ∙ G.·IdL _

          shift : (q : Right) (u : S₊∙ (suc (suc m)) →∙ B) →
            Σ[ q′ ∈ Right ] value q′ ≡ value q G.· fst put ∣ u ∣₂
          shift q u = q ∙ s , read q (q ∙ s)
            ∙ cong (λ z → value q G.· fst put ∣ z ∣₂)
              (cong A.R.map (assoc (sym q) q s ∙ cong (_∙ s) (lCancel q) ∙ sym (lUnit s))
                ∙ Iso.sec A.R.comparison u)
            where
            s : const∙ (S₊∙ (suc m)) B ≡ const∙ _ _
            s = Iso.inv A.R.comparison u

    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
    open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isSurjective)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'Gr)

    open IsGroupHom

    C₂ = ℤGroup/ 2
    private module H = GroupStr (snd C₂)

    module At {m n : ℕ} {B : Pointed₀} (g : S₊∙ (suc n) →∙ B)
      (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      open CoextensionVariation.At g h public
      Y = π'Gr (suc m) B
      Represents : fst X → Type
      Represents x = T.∥ Σ[ q ∈ Right ] value q ≡ x ∥₁

      module With (cover : GroupHom C₂ Y) (onto : isSurjective cover)
        (test : GroupHom X C₂) (u : S₊∙ (suc (suc m)) →∙ B)
        (detect : ¬ (fst test (fst put ∣ u ∣₂) ≡ fzero)) where
        private
          d : fst Y → Fin 2
          d y = fst test (fst put y)

          abstract
            live : ¬ (d (fst cover fone) ≡ fzero)
            live eq = T.rec Empty.isProp⊥ (λ { (v , t) → detect (cong d (sym t) ∙ kills v) }) (onto ∣ u ∣₂)
              where
              kills : (x : Fin 2) → d (fst cover x) ≡ fzero
              kills = ℤ/2-elim (cong d (pres1 (snd cover))
                ∙ cong (fst test) (pres1 (snd put)) ∙ pres1 (snd test)) eq

            mono : (y : fst Y) → d y ≡ fzero → y ≡ GroupStr.1g (snd Y)
            mono y e = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
              ∙ every v (cong d t ∙ e) }) (onto y)
              where
              every : (x : Fin 2) → d (fst cover x) ≡ fzero → fst cover x ≡ GroupStr.1g (snd Y)
              every = ℤ/2-elim (λ _ → pres1 (snd cover)) (λ q → Empty.rec (live q))

            one : d ∣ u ∣₂ ≡ fone
            one = check (d ∣ u ∣₂) detect
              where
              check : (x : Fin 2) → ¬ (x ≡ fzero) → x ≡ fone
              check = ℤ/2-elim (λ t → Empty.rec (t refl)) (λ _ → refl)

        Normal : fst X → Type
        Normal x = Represents x × (fst test x ≡ fzero)

        Selected : Type
        Selected = Σ[ x ∈ fst X ] Normal x

        abstract
          normalize : (q : Right) → Selected
          normalize q = check (fst test (value q)) refl
            where
            check : (v : Fin 2) → fst test (value q) ≡ v → Selected
            check = ℤ/2-elim (λ e → value q , T.∣ q , refl ∣₁ , e)
              (λ e → value (fst (shift q u)) , T.∣ fst (shift q u) , refl ∣₁ ,
                cong (fst test) (snd (shift q u)) ∙ pres· (snd test) (value q) (fst put ∣ u ∣₂)
                ∙ cong₂ H._·_ e one)

          unique : isProp Selected
          unique (x , a , s) (y , b , t) = Σ≡Prop (λ _ → isProp× T.squash₁ (H.is-set _ _))
            (T.rec2 (G.is-set _ _) (λ { (q , u) (r , v) → compare q r u v }) a b)
            where
            compare : (q r : Right) → value q ≡ x → value r ≡ y → x ≡ y
            compare q r u v = sym u ∙ sym (G.·IdR _) ∙ cong (value q G.·_)
              (sym (cong (fst put) (mono z zero) ∙ pres1 (snd put))) ∙ sym (read q r) ∙ v
              where
              z : fst Y
              z = ∣ difference q r ∣₂
              zero : d z ≡ fzero
              zero = sym (H.·IdL _) ∙ cong (H._· d z) (sym (cong (fst test) u ∙ s))
                ∙ sym (pres· (snd test) (value q) (fst put z))
                ∙ cong (fst test) (sym (read q r) ∙ v) ∙ t

        choose : T.∥ Right ∥₁ → Selected
        choose = T.rec unique normalize

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Fin.Base using (fzero)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isSurjective; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import ThreeCellNormalized using (bottom; module M; module Cone; module Stage)
  open import MarkedTripleRise using (twice)
  open import NormalizedFourthSquare using (Class; Boundary)
  import ThreeCellObstruction as Test
  import HopfReader
  import JamesExact
  module Select = BinaryCoextensionChoice using (module At; C₂)

  module Input (ν₆₂ : S₊∙ 65 →∙ S₊∙ 62) (z : Class) where
    module A = Select.At Stage.c ν₆₂
    open A public using (Represents; Right; value)
    test = Test.test z

    module At (f : S₊∙ 63 →∙ S₊∙ 60) (g : S₊∙ 66 →∙ S₊∙ 63)
      (first : HopfReader.At.Detects 60 4 63 f) (last : HopfReader.At.Detects 63 4 66 g)
      (bd : Boundary z) (sixth : GroupEquiv Select.C₂ (π'Gr 65 (S₊∙ 60)))
      (fifth : isContr (π' 66 (S₊∙ 61))) where
      private
        module J = JamesExact.Cell 58 (sphereConnected 60) 58 (twice 59) using (module At)
        cover : GroupHom Select.C₂ (π'Gr 65 M.Cofiber)
        cover = compGroupHom (GroupEquiv→GroupHom sixth) (π'∘∙Hom 65 M.quotient)
        u : S₊∙ 66 →∙ M.Cofiber
        u = M.quotient ∘∙ (f ∘∙ g)

        abstract
          onto : isSurjective cover
          onto x = T.map (λ { (v , t) → invEq (fst sixth) v ,
            cong (fst (π'∘∙Hom 65 M.quotient)) (secEq (fst sixth) v) ∙ t })
            (J.At.exact 65 (53 , refl) x (isContr→isProp fifth _ (1π' 66)))

          detects : ¬ (fst test (fst A.put ∣ u ∣₂) ≡ fzero)
          detects t = Test.On.evaluates f g first last z bd
            (cong (λ w → fst test ∣ w ∣₂)
              (∘∙-assoc bottom f g ∙ ∘∙-assoc Cone.quotient M.quotient (f ∘∙ g)) ∙ t)

      module C = A.With cover onto test u detects using (Normal; Selected; choose; unique)
      open C public using (Selected; Normal; choose; unique)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π')
open import ThreeCellNormalized public using (D; r; bottom; η₆₀)
open import HopfWitnesses using (ν; ν₆₀; nu60)
open import SuspensionComposition using (raise)
open FourthSquareObservation using (operation; boundary; normalized)
open import MarkedSixth using (sixth-stem)
import VanishingClient
import RaisedHopf
import HopfReader
import CayleyDicksonPointedProjection as Quaternionic
import StemThree.SphereThomSqFour as Four

import MooreEtaNuCone
import TodaPostcomposition

ν₆₂ : S₊∙ 65 →∙ S₊∙ 62
ν₆₂ = raise 6 3 58 ν

ν₆₃ : S₊∙ 66 →∙ S₊∙ 63
ν₆₃ = raise 6 3 59 ν

module Model = MooreEtaNuCone.At.Step η₆₀ ν₆₂ r
module Input = ThreeCellSelector.Input ν₆₂ operation
open Input public using (test; Represents)

private
  j = Model.U.A.quotient
  module Translate = TodaPostcomposition.Along j (idfun∙ _) j (∘∙-idˡ j) Model.U.c ν₆₂ using (same)
  module Q = Quaternionic.Q.Hopf.Uniform
  module N = RaisedHopf.At 6 3 4 ν ≤-refl (Four.Family.witness Q.family Q.northChart Q.totalEquiv)
    using (detects)
  abstract
    nu63 : HopfReader.At.Detects 63 4 66 ν₆₃
    nu63 = N.detects 58 (3 , refl)

  module M = Input.At ν₆₀ ν₆₃ nu60 nu63 boundary (sixth-stem 52) (VanishingClient.fifth 54)
    using (Selected; choose; unique)

  abstract
    chosen : M.Selected
    chosen = M.choose Model.right

γ : π' 66 D
γ = fst chosen

abstract
  represents : T.∥ Σ[ q ∈ Model.Right ] ∣ Model.coextension q ∣₂ ≡ γ ∥₁
  represents = T.map (λ { (q , eq) → q , cong ∣_∣₂ (sym (Translate.same q)) ∙ eq }) (fst (snd chosen))

  reads : fst test γ ≡ fzero
  reads = snd (snd chosen)

  unique : (x : π' 66 D) → Represents x → fst test x ≡ fzero → x ≡ γ
  unique x member marked = cong fst (M.unique (x , member , marked) chosen)
