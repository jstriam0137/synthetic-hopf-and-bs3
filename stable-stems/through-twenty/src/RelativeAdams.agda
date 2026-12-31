{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RelativeAdams where

-- Comparisons of Adams stages and observations in a relative filtration.

module StageMap where
  -- A map of spaces need not preserve the chosen observations. In the
  -- range where the source observations generate cohomology, precomposing
  -- by the next projection kills all the relevant obstructions at once.
  open import Cubical.Foundations.Prelude hiding (Lift; lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import SteenrodChains using (Profile; shift)
  open import AdamsStage
  open import SteenrodBasisCoverage using (True)
  open ST using (∣_∣₂)

  module Over (Q : Profile) (b : ℕ) (X : Pointed₀) (o : Spots Q b X)
    (D : ℕ) (ready : State.Ready Q b X o D) where
    module A = State Q b X o
    open A.S using (next; projection; projection-null; q)

    abstract
      zero : (d : ℕ) → d ≤ D → (u : coHomRed (suc (b + d)) ℤ/2 X) →
        coHomFun∙ (suc (b + d)) projection u ≡ 0ₕ∙ _
      zero d h u = T.rec (ST.squash₂ _ _) (λ { (v , e) →
        cong (coHomFun∙ _ projection) (sym e) ∙ F.compose projection q v
        ∙ cong (λ k → coHomFun∙ _ k v) projection-null ∙ F.constant _ _ v })
        (fst (snd (snd ready)) d h u)
        where module F = Functor ℤ/2 (suc (b + d))

    module To (P : Profile) (c : ℕ) (Y : Pointed₀) (v : Spots P c Y) where
      module B = State P c Y v
      Inside = (i : B.E.Idx) → Σ[ d ∈ ℕ ] (d ≤ D) × (c + shift P (fst i) ≡ b + d)
      module Along (f : X →∙ Y) where
        module L = Coordinates v (f ∘∙ projection)
        Lift = L.LiftData

        abstract
          lift : Inside → T.∥ Lift ∥₁
          lift inside = L.merely-lift (λ i →
            sym (cong ∣_∣₂ (∘∙-assoc (v i) f projection))
            ∙ subst (λ n → (u : coHomRed (suc n) ℤ/2 X) →
                  coHomFun∙ (suc n) projection u ≡ 0ₕ∙ (suc n))
                (sym (snd (snd (inside i)))) (zero (fst (inside i)) (fst (snd (inside i))))
                ∣ v i ∘∙ f ∣₂)

    module Same (P : Profile) (Y : Pointed₀) (v : Spots P b Y) where
      open To P b Y v public
      inside : True (Tests.degrees P D) → Inside
      inside ok i = shift P (fst i) , Tests.high P D ok (fst i) (<ᵗ→< (snd i)) , refl

module TowerMap where
  -- A sequence of stage comparisons transports membership in the
  -- filtration, even when each next lift is only merely available.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import AdamsStage using (Spots)
  open import SteenrodChains using (Profile)
  open import BinaryTowerLES using (V; module Observation)
  open import TowerEstimate using (Tower; step; end; last)
  open import TowerPrimary using (down)

  module At (k : ℕ) where
    Carries : {X Y : Pointed₀} → Tower X → Tower Y → Type₀
    Carries {X} {Y} s t = (j : X →∙ Y) (v : fst (V k (last s))) →
      isInIm (down t k) (fst (π'∘∙Hom k j) (fst (down s k) v))

    terminal : {X Y : Pointed₀} → Carries {X} {Y} end end
    terminal j v = T.∣ _ , refl ∣₁

    module Across (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X)
      (Q : Profile) (c : ℕ) (Y : Pointed₀) (r : Spots Q c Y) where
      module A = Observation P b X o
      module B = Observation Q c Y r

      Lifts = (j : X →∙ Y) → T.∥ Σ[ f ∈ (A.Y →∙ B.Y) ]
        B.S.projection ∘∙ f ≡ j ∘∙ A.S.projection ∥₁

      abstract
        square : (j : X →∙ Y) (f : A.Y →∙ B.Y) →
          B.S.projection ∘∙ f ≡ j ∘∙ A.S.projection → (u : fst (V k A.Y)) →
          fst (B.proj k) (fst (π'∘∙Hom k f) u) ≡ fst (π'∘∙Hom k j) (fst (A.proj k) u)
        square j f e = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ST.∣_∣₂ (sym (∘∙-assoc B.S.projection f u) ∙ cong (_∘∙ u) e
            ∙ ∘∙-assoc j A.S.projection u)

        extend : {s : Tower A.Y} {t : Tower B.Y} → Lifts → Carries s t →
          Carries (step P b o s) (step Q c r t)
        extend {s} l h j v = T.rec T.squash₁ (λ { (f , e) →
          T.map (λ { (w , p) → w , cong (fst (B.proj k)) p ∙ square j f e (fst (down s k) v) })
            (h f v) }) (l j)

module Reflection where
  -- A nonzero observation forces the next observation on a lift of
  -- the double. Read backwards, a dyadic period forces the preceding
  -- observation to vanish, provided the next one vanishes at half that period.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Sum.Base as Sum using ()
  open import Cubical.Data.Nat using (ℕ; suc; zero)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import BinaryTowerLES using (V; module Op)
  open import AdamsAugmentation using (module TwoValues)
  open import DyadicPowers using (dyadic)
  import TowerDoubleLift
  open ST using (∣_∣₂)
  open IsGroupHom

  module At (k : ℕ) (G : Group₀) where
    module A = GroupStr (snd G)
    module H = TowerDoubleLift.At k using (Step)
    W = V (suc k)
    D = EM∙ ℤ/2 (suc (suc k))

    Vanishes : {X : Pointed₀} → ℕ → GroupHom (W X) G → (X →∙ D) → Type₀
    Vanishes {X} n f a = (x : fst (W X)) → dyadic G n (fst f x) ≡ A.1g →
      isInKer (π'∘∙Hom (suc k) a) x

    private
      twice : (n : ℕ) (x : fst G) → dyadic G n (Op.twice G x) ≡ dyadic G (suc n) x
      twice zero x = refl
      twice (suc n) x = cong (Op.twice G) (twice n x)

    abstract
      back : {X Y : Pointed₀} (p : GroupHom (W Y) (W X)) (f : GroupHom (W X) G)
        (a : X →∙ D) (b : Y →∙ D) → H.Step {X} {Y} p ∣ a ∣₂ ∣ b ∣₂ →
        (n : ℕ) → Vanishes n (compGroupHom p f) b → Vanishes (suc n) f a
      back {X} {Y} p f a b step n h = ST.elim
        (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        (λ u z → Sum.rec (λ q → q)
          (λ q → Empty.rec (T.rec Empty.isProp⊥ (λ { (v , live , d) →
            live (h ∣ v ∣₂ (cong (dyadic G n) (cong (fst f) d ∙ pres· (snd f) ∣ u ∣₂ ∣ u ∣₂)
              ∙ twice n (fst f ∣ u ∣₂) ∙ z)) })
            (step u (λ e → TwoValues.S.nonzero (suc (suc k)) (sym q ∙ e)))))
          (TwoValues.cases (suc (suc k)) ∣ a ∘∙ u ∣₂))

      shorten : {X : Pointed₀} (n : ℕ) (f : GroupHom (W X) G) (a : X →∙ D) →
        Vanishes (suc n) f a → Vanishes n f a
      shorten n f a h x z = h x (cong (Op.twice G) z ∙ A.·IdR _)

      pass : {X Y Z : Pointed₀} (f : GroupHom (W X) G)
        (p : GroupHom (W Y) (W X)) (q : GroupHom (W Z) (W Y)) (n : ℕ) →
        ((x : fst (W X)) → dyadic G n (fst f x) ≡ A.1g → isInIm p x) →
        ((y : fst (W Y)) → dyadic G n (fst (compGroupHom p f) y) ≡ A.1g → isInIm q y) →
        (x : fst (W X)) → dyadic G n (fst f x) ≡ A.1g → isInIm (compGroupHom q p) x
      pass f p q n left right x h = T.rec T.squash₁ (λ { (y , e) →
        T.map (λ { (z , d) → z , cong (fst p) d ∙ e })
          (right y (cong (dyadic G n) (cong (fst f) e) ∙ h)) }) (left x h)

module OddMultiple where
  -- A binary observation vanishing on a projection kernel can be read
  -- equally well over any negated odd multiple of the projected class.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Int using (pos; pos+)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import DyadicPowers using (dyadic; size)
  open import CyclicDyadic using (module Powers)
  open IsGroupHom

  module At {A G H : Group₀} (p : GroupHom A G) (r : GroupHom A H)
    (ker : (x : fst A) → isInKer p x → isInKer r x)
    (two : (x : fst A) → isInKer r (GroupStr._·_ (snd A) x x)) where
    private
      module U = GroupStr (snd A)
      module V = GroupStr (snd G)
      module W = GroupStr (snd H)

      abstract
        even : (k : ℕ) (x : fst A) → isInKer r (pos (k + k) ℤ[ A ]· x)
        even k x = cong (fst r)
          (cong (λ i → i ℤ[ A ]· x) (pos+ k k) ∙ distrℤ· A x (pos k) (pos k))
          ∙ two _

        odd : (k : ℕ) (x : fst A) → fst r (pos (suc (k + k)) ℤ[ A ]· x) ≡ fst r x
        odd k x = pres· (snd r) x (pos (k + k) ℤ[ A ]· x)
          ∙ cong (fst r x W.·_) (even k x) ∙ W.·IdR _

    abstract
      read : (n k : ℕ) (z : fst G) (v w : fst A) → fst p v ≡ dyadic G n z →
        pos (suc (k + k) · size n) ℤ[ G ]· z ≡ V.inv (fst p w) →
        isInKer r w → isInKer r v
      read n k z v w e h l = sym (W.·IdR (fst r v))
        ∙ cong₂ W._·_ (sym (odd k v)) (sym l)
        ∙ sym (pres· (snd r) _ w)
        ∙ ker ((pos m ℤ[ A ]· v) U.· w) (pres· (snd p) _ w
          ∙ cong (V._· fst p w) (homPresℤ· p v (pos m)
            ∙ cong (pos m ℤ[ G ]·_) (e ∙ sym (Powers.read G n z))
            ∙ sym (multiply G z m (size n)) ∙ h) ∙ V.·InvL _)
        where
        m : ℕ
        m = suc (k + k)

module TwoDirections where
  -- An order-four target is filled once the kernel of projection hits
  -- one direction and the fibre over a prescribed point avoids zero.
  open import Cubical.Foundations.Prelude
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StemThree.BoundExhaustion using (exhausts)
  import CosetFamilies as F
  open IsGroupHom

  module At {G H Z : Group₀} (f : GroupHom G H) (p : GroupHom G Z)
    (x : fst G) (px : isInKer p x) (nz : ¬ isInKer f x)
    (y : fst G) (off : (a : fst G) → fst p a ≡ fst p y → ¬ isInKer f a) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      module C = GroupStr (snd Z)
      j : GroupHom (kerGroup p) G
      j = fst , makeIsGroupHom (λ _ _ → refl)

      abstract
        outside : (a : fst (kerGroup p)) → ¬ (fst f y ≡ fst f (fst a))
        outside (a , h) e = off (y A.· A.inv a)
          (pres· (snd p) y _ ∙ cong (fst p y C.·_)
            (presinv (snd p) a ∙ cong C.inv h ∙ sym (C.·IdL _) ∙ C.·InvR _) ∙ C.·IdR _)
          (pres· (snd f) y _ ∙ cong₂ B._·_ e (presinv (snd f) a) ∙ B.·InvR _)

      pair : F.Family 4 f
      pair = F.Extend.double f j y outside 2 (F.Pair.two (compGroupHom j f) (x , px) nz)

    abstract
      onto : Bound 4 (fst H) → isSurjective f
      onto small h = T.map (λ { (i , e) → fst pair i , e })
        (exhausts {m = 4} small (λ i → fst f (fst pair i)) (snd pair) h)
