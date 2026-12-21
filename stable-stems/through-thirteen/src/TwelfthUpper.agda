{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthUpper where

-- Upper suspension maps, their James invariants and the last critical square.

module Diagram where
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compSurjective)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate)
  open import JamesInvariant using () renaming (module James to JamesH)
  import JamesSuspension as James
  import HopfKernel.Brunerie as Whitehead
  import SquareOrder

  module Nine = JamesH 7 18 (4 , refl) (3 , refl)
  module Ten = JamesH 8 19 (6 , refl) (5 , refl)
  module Eleven = JamesH 9 20 (8 , refl) (7 , refl)
  module Twelve = James.Next 10 21
  module Thirteen = Whitehead.Critical 11
  A₉ = π'Gr 20 (S₊∙ 9)
  A₁₀ = Nine.Y
  A₁₁ = Ten.Y
  A₁₂ = Eleven.Y
  A₁₃ = Thirteen.G
  Stable = Stem.G 12 0

  E₉ = Nine.E
  E₁₀ = Ten.E
  E₁₁ = Eleven.E
  E₁₂ = Twelve.E
  E₁₃ = Thirteen.E
  H₁₀ = Nine.H
  H₁₁ = Ten.H
  H₁₂ = Eleven.H

  module R₁₂ = Twelve.InRange (11 , refl) (10 , refl)
  abstract
    onto-E₁₂ : isSurjective E₁₂
    onto-E₁₂ = R₁₂.onto
      (James.Integral.injective 22 Twelve.J.W.w (SquareOrder.EvenSquare.On.infinite 10 tt))

    onto-twelve : isSurjective (iterate 23 11 2)
    onto-twelve = compSurjective E₁₂ E₁₃ onto-E₁₂ Thirteen.suspension-onto

module CriticalSquare where
  -- The critical square on S¹³ survives. Only the primary relation
  -- Sq² Sq¹² = Sq¹⁴ + Sq¹³ Sq¹ is needed.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (idEquiv; compEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.Data.Nat using (_∸_; znots)
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.HSpace using (HSpace)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
  open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
  import Hopf.Homotopy.ConnectedHSpaceHopf as Connected
  import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Algebra.AdemWordCancellation as Adem
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Laws
  open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
  import SquareOrder
  import HopfKernel.Brunerie as Brunerie

  private
    module Obstruction (X : Type₀) (c : Thom.Classes 14 X) where
      module M = Thom.Classes c
      module Q = Total.Construction X
      module A = AbGroupStr (snd Q.total)
      u : coHom 14 ℤ/2 X
      u = fst (fst M.lower) fone
      module C = Adem.At.With Q.total (Laws.Construction.action X)
        (Exp.At.double-zero X) (Q.ι 14 u)

      abstract
        impossible : isContr (coHom 15 ℤ/2 X) → isContr (coHom 26 ℤ/2 X) → ⊥
        impossible gap₁ gap₁₂ = Q.Sq-reflects-nonzero 14 14 ≤-refl u
          (λ p → M.cup-square-nonzero (sym (SqH-top 14 ≤-refl u) ∙ p))
          (sym (A.+IdR _) ∙ cong (C.value (14 ∷ []) A.+_) (sym rest)
            ∙ C.cancels 2 ((14 ∷ []) ∷ (2 ∷ 12 ∷ []) ∷ (13 ∷ 1 ∷ []) ∷ []) refl)
          where
          left : C.value (2 ∷ 12 ∷ []) ≡ A.0g
          left = cong (fst (Q.Sq 2))
            (Q.Sq-lifts-zero 14 12 (2 , refl) u (isContr→isProp gap₁₂ _ _))
            ∙ IsGroupHom.pres1 (snd (Q.Sq 2))
          right : C.value (13 ∷ 1 ∷ []) ≡ A.0g
          right = cong (fst (Q.Sq 13))
            (Q.Sq-lifts-zero 14 1 (13 , refl) u (isContr→isProp gap₁ _ _))
            ∙ IsGroupHom.pres1 (snd (Q.Sq 13))
          rest : C.read ((2 ∷ 12 ∷ []) ∷ (13 ∷ 1 ∷ []) ∷ []) ≡ A.0g
          rest = cong₂ A._+_ left (A.+IdR _ ∙ right) ∙ A.+IdL _

    abstract
      impossible : ¬ HSpace (S₊∙ 13)
      impossible h = Obstruction.impossible F.attachment F.classes
        (F.cohomology-gap 1 ≤-refl (12 , refl)) (F.cohomology-gap 12 (11 , refl) (1 , refl))
        where
        module H = Connected.Hopf h (positiveSpherePaths 12)
        module F = Thom.SphereFamily 12 26 (λ p → znots (cong (_∸ 13) p))
          (ptSn 14) H.family (idEquiv (S₊ 13))
          (compEquiv H.total-space-equiv (isoToEquiv (IsoSphereJoin 13 13)))

  abstract
    nonzero : ¬ (Brunerie.Critical.square 11 ≡ 1π' 25)
    nonzero p = T.rec isProp⊥ impossible (SquareOrder.FoldExtension.On.extend 11 p)

module Obstructions where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; GroupEquiv; IsGroupHom; isSurjective; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; isPropIsSurjective)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.ClassicalLow using (first)
  open import StableSecond using (second-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import SuspensionComposition using (iterate)
  open Diagram
  open IsGroupHom

  -- A class w killed further up can remove a binary obstruction to
  -- desuspension. Its first desuspension must have nonzero obstruction
  -- if w has no double desuspension.
  module Binary {A B C D Z : Group₀}
    (E : GroupHom A B) (H : GroupHom B Z)
    (exact : (x : fst B) → isInKer H x → isInIm E x)
    (e : GroupEquiv (ℤGroup/ 2) Z)
    (f : GroupHom B C) (g : GroupHom C D)
    (w : fst C) (killed : isInKer g w) where

    module U = GroupStr (snd B)
    module V = GroupStr (snd D)
    module W = GroupStr (snd Z)
    module Chart₂ = Chart 1 Z e
    up = compGroupHom f g
    one = fst (fst e) (1 , tt)
    Mark = T.∥ Σ[ x ∈ fst B ] (fst f x ≡ w) × (fst H x ≡ one) ∥₁

    private
      cases : (x : fst B) → isInKer H x ⊎ (fst H x ≡ one)
      cases x = at (invEq (fst e) (fst H x)) (secEq (fst e) _)
        where
        at : (i : Fin 2) → fst (fst e) i ≡ fst H x → isInKer H x ⊎ (fst H x ≡ one)
        at (0 , _) q = inl (sym q ∙ pres1 (snd e))
        at (1 , _) q = inr (sym q)
        at (2 , ())

      correct : (z : fst B) → fst f z ≡ w → fst H z ≡ one →
        (x : fst B) → isInIm (compGroupHom E up) (fst up x)
      correct z q h x with cases x
      ... | inl p = T.map (λ { (v , t) → v , cong (fst up) t }) (exact x p)
      ... | inr p = T.map (λ { (v , t) → v ,
          cong (fst up) t ∙ pres· (snd up) x _
          ∙ cong (fst up x V.·_) (presinv (snd up) z
            ∙ cong V.inv (cong (fst g) q ∙ killed) ∙ GroupTheory.inv1g D)
          ∙ V.·IdR _ })
        (exact (x U.· U.inv z) (pres· (snd H) x _
          ∙ cong₂ W._·_ (p ∙ sym h) (presinv (snd H) z) ∙ W.·InvR _))

    abstract
      twice : (x : fst B) → isInIm E (pos 2 ℤ[ B ]· x)
      twice x = exact _ (homPresℤ· H x (pos 2) ∙ Chart₂.period _)

      mark : isInIm f w → ¬ isInIm (compGroupHom E f) w → Mark
      mark lifting separate = T.map (λ { (x , q) → x , q , read x q }) lifting
        where
        read : (x : fst B) → fst f x ≡ w → fst H x ≡ one
        read x q with cases x
        ... | inl p = Empty.rec (separate (T.map (λ { (v , t) → v , cong (fst f) t ∙ q }) (exact x p)))
        ... | inr p = p

      descend : Mark → isSurjective up → isSurjective (compGroupHom E up)
      descend m onto = T.rec (isPropIsSurjective (compGroupHom E up))
        (λ { (z , q , h) y → T.rec T.squash₁ (λ { (x , p) →
          subst (isInIm (compGroupHom E up)) p (correct z q h x) }) (onto y) }) m

  W₁₃ : fst A₁₃
  W₁₃ = Thirteen.square

  η₂₃ = fst (fst (first 20)) (1 , tt)
  W₁₂η : fst A₁₂
  W₁₂η = fst Twelve.Current.attaching η₂₃

  module Top = Binary E₁₁ H₁₂ Eleven.exact (first 18) E₁₂ E₁₃ W₁₃
    Thirteen.square-suspends-to-zero
  module Next = Binary E₁₀ H₁₁ Ten.exact (second-stem 15) E₁₁ (iterate 23 11 2) W₁₂η
    (cong (fst E₁₃) (Twelve.Current.killed η₂₃) ∙ pres1 (snd E₁₃))

  Mark₁₃ = Top.Mark
  Mark₁₂ = Next.Mark
  Separate₁₃ = ¬ isInIm (iterate 22 10 2) W₁₃
  Separate₁₂ = ¬ isInIm (iterate 21 9 2) W₁₂η

  abstract
    mark-thirteen : Separate₁₃ → Mark₁₃
    mark-thirteen = Top.mark (onto-E₁₂ W₁₃)

    mark-twelve : isInIm E₁₁ W₁₂η → Separate₁₂ → Mark₁₂
    mark-twelve = Next.mark

    onto-eleven : Mark₁₃ → isSurjective (iterate 22 10 3)
    onto-eleven m = Top.descend m onto-twelve

    onto-ten : Mark₁₃ → Mark₁₂ → isSurjective (iterate 21 9 4)
    onto-ten m n = Next.descend n (onto-eleven m)

    -- The first doubling lifts to S¹¹ without choosing a mark.
    twice-eleven : (x : fst Stable) → isInIm (iterate 22 10 3) (pos 2 ℤ[ Stable ]· x)
    twice-eleven x = T.rec T.squash₁ (λ { (y , p) → T.map
      (λ { (z , q) → z , cong (fst (iterate 23 11 2)) q
        ∙ homPresℤ· (iterate 23 11 2) y (pos 2)
        ∙ cong (pos 2 ℤ[ Stable ]·_) p }) (Top.twice y) }) (onto-twelve x)

module EtaLift where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·ℤ)
  open import StableStems.ClassicalLow using (first; first-at-one)
  open import StemSeven.Cyclic120 using (module Chart)
  open import HopfStable.PositiveHopf using (degree-basis)
  open import LowProducts using (η; module StableRight)
  import CriticalEleven
  import JamesSuspension
  open Diagram
  open Obstructions

  private
    -- Any integer annihilating an element of exact order two also
    -- annihilates every element of order dividing two.
    module Parity {A B : Group₀} (a : fst A) (b : fst B)
      (nonzero : ¬ (a ≡ GroupStr.1g (snd A)))
      (aa : GroupStr._·_ (snd A) a a ≡ GroupStr.1g (snd A))
      (bb : GroupStr._·_ (snd B) b b ≡ GroupStr.1g (snd B)) where
      module U = GroupStr (snd A)
      module V = GroupStr (snd B)

      positive : (n : ℕ) → pos n ℤ[ A ]· a ≡ U.1g → pos n ℤ[ B ]· b ≡ V.1g
      positive zero p = refl
      positive (suc zero) p = Empty.rec (nonzero (sym (U.·IdR a) ∙ p))
      positive (suc (suc n)) p = V.·Assoc b b y ∙ cong (V._· y) bb ∙ V.·IdL y
        ∙ positive n (sym (U.·Assoc a a x ∙ cong (U._· x) aa ∙ U.·IdL x) ∙ p)
        where
        x : fst A
        x = pos n ℤ[ A ]· a
        y : fst B
        y = pos n ℤ[ B ]· b

      transfer : (z : ℤ) → z ℤ[ A ]· a ≡ U.1g → z ℤ[ B ]· b ≡ V.1g
      transfer (pos n) p = positive n p
      transfer (negsuc n) p = ℤ·-negsuc B n b
        ∙ cong V.inv (positive (suc n) (sym (GroupTheory.invInv A _)
          ∙ cong U.inv (sym (ℤ·-negsuc A n a) ∙ p) ∙ GroupTheory.inv1g A))
        ∙ GroupTheory.inv1g B

    module Q = CriticalEleven.Square
    module C = Chart 1 Eleven.Z (first 18)
    module V = GroupStr (snd Eleven.Z)
    P = π'∘∙Hom 20 Q.w
    right = StableRight.precompose 1 18 (η 18) (S₊∙ 21)
    D = π'Gr 20 (S₊∙ 21)
    e = degree-basis 20
    F = compGroupHom (GroupEquiv→GroupHom e) right
    b = fst F (pos 1)
    module Test = Parity {Q.G} {Eleven.Z} Q.square b Q.nonzero Q.twice
      (cong (b V.·_) (sym (V.·IdR b)) ∙ C.period b)

    abstract
      even : (x : fst D) → isInKer P x → isInKer right x
      even x p = cong (fst right) (sym q)
        ∙ cong (fst F) (sym (rUnitℤ·ℤ z)) ∙ homPresℤ· F (pos 1) z
        ∙ Test.transfer z (sym (JamesSuspension.Integral.value 20 Q.w z)
          ∙ cong (fst P) q ∙ p)
        where
        z : ℤ
        z = invEq (fst e) x
        q : fst (fst e) z ≡ x
        q = secEq (fst e) x

  -- The obstruction to desuspending W₁₂ lies in the degree group
  -- of S²¹. It annihilates W₁₁, so it has even degree.
  -- Precomposing with η kills that degree and hence the obstruction.
  import JamesInvariant as Boundary
  private
    module Law = Boundary.With 9 19 (9 , refl) (8 , refl) {20} (η 17) (8 , refl) (7 , refl)
    post-η = StableRight.precompose 1 20 (η 20) (S₊∙ 12)
    abstract
      lift-η : (x : fst Law.A.Y) → isInIm E₁₁ (fst post-η x)
      lift-η x = Law.B.exact (fst post-η x)
        (Law.natural x ∙ even (fst Law.A.H x) (Law.A.killed x))

  abstract
    desuspend : isInIm E₁₁ W₁₂η
    desuspend = subst (isInIm E₁₁) (sym (cong (fst Twelve.Current.attaching)
      (first-at-one 20))) (lift-η Twelve.J.W.square)

    separated-mark : Separate₁₂ → Mark₁₂
    separated-mark = mark-twelve desuspend
