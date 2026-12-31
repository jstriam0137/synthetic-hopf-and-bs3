{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenTraceSelection where

-- Normalize the right nullhomotopy of ν₆,η₉,σ²₁₀ by a pair of finite readings.
-- The suspended component measures the stable difference, and the second
-- reading uses η₂₄ to isolate the one remaining variation visible to ν₆.

private module JointTrackSelection where
  -- Select an attained pair of readings of the nullhomotopies of f.
  -- Only the least pair is selected. The witness family may still
  -- have many components.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
  open import Cubical.Foundations.HLevels using (isSet×)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Sigma using (_×_; ≃-×)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
  open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
  open import Cubical.HITs.Susp using (Susp∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  import LeastAttainedComponent as Least
  import NullComponents as N
  open ST using (∣_∣₂; ∥_∥₂)

  module At {m n : ℕ} {X Y A B : Pointed₀} {D : Type₀}
    (f : X →∙ Y) (g : A →∙ B)
    (finite : isFinSet ∥ Susp∙ (typ X) →∙ Y ∥₂) (exists : T.∥ N.Null f ∥₁)
    (up : N.Null f → N.Null g) (origin : ∥ N.Null g ∥₂)
    (order : ∥ Susp∙ (typ A) →∙ B ∥₂ ≃ Fin m)
    (test : N.Null f → D) (small : isSet D) (labels : D ≃ Fin n) where
    private
      source : isFinSet ∥ N.Null f ∥₂
      source = T.rec isPropIsFinSet (λ p → EquivPresIsFinSet (N.At.chart f ∣ p ∣₂) finite) exists
      e = compEquiv (invEquiv (N.At.chart g origin)) order
      at : N.Null f → ∥ N.Null g ∥₂ × D
      at p = ∣ up p ∣₂ , test p
      chart = compEquiv (ST.setTruncIdempotent≃ (isSet× ST.squash₂ small))
        (compEquiv (≃-× e labels) (isoToEquiv (Iso-Fin×Fin-Fin· {m} {n})))
      module M = Least.At at source chart exists
    open M public using (Selected; attained)

    abstract
      same : (p q : Selected) → at (fst p) ≡ at (fst q)
      same p q = cong (ST.rec (isSet× ST.squash₂ small) (λ z → z)) (M.same p q)

      upper : (p q : Selected) → ∣ up (fst p) ∣₂ ≡ ∣ up (fst q) ∣₂
      upper p q = cong fst (same p q)

      lower : (p q : Selected) → test (fst p) ≡ test (fst q)
      lower p q = cong snd (same p q)

private module NineteenEtaTrace where
  -- The octonionic coordinate of a desuspension, multiplied by
  -- three, vanishes after η₉. On the suspended summand this follows
  -- by desuspending once more. On the Whitehead summand it is
  -- enough that the third stable stem annihilates σ.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.Data.Sum as Sum
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.Third using (third-stem; third-stem-at-one)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import StableStems.Range using (module Stem)
  open import LowProducts using (η; ν; module StableRight)
  open import BS3OctonionicProjection using (projection)
  open import SuspensionComposition using (iterate; module Post)
  open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
  open import SeventeenEighthPassage using (A₈; E₈; A₇; E₇)
  open import SeventeenEightKernel using (U; H₈; even)
  open import SeventeenEightOnto using (onto)
  open import SixteenNineExact using (E₉; E₁₀; P₁₀; module Ten)
  open import SixteenEleven using (module Line)
  import SeventeenEightKernel as Trace
  import SixteenNineExact
  import SixteenEighthPassage as Lower
  import SixteenMiddle
  import TenthSuspensions as D
  import OctonionicSplitting as Oct
  import MarkedNullHopf
  import NullHopf
  import JamesDifferential
  open S using (∣_∣₂)
  open IsGroupHom

  private
    scale = Torsion.scale U (π'-comm 23 {A = S₊∙ 15}) 3
    module R = JamesDifferential.Along.Onto E₈ (compGroupHom H₈ scale) even onto

  read = R.hom
  triangle : (x : fst A₈) → fst read (fst E₈ x) ≡ pos 3 ℤ[ U ]· fst H₈ x
  triangle = R.triangle

  private
    post = π'∘∙Hom 25 (η 6)
    test = compGroupHom post read
    pre = StableRight.precompose 7 10 (σ 10) (S₊∙ 9)
    E = suspMapπ'Hom {A = S₊∙ 7} 16
    top = StableRight.precompose 7 9 (σ 9) (S₊∙ 15)
    module C = Chart 23 (Stem.G 3 10) (third-stem 10)
    module B = GroupStr (snd U)

    abstract
      double : (x : fst A₇) → isInKer read (fst E₈ (fst E₇ x))
      double x = triangle _ ∙ cong (fst scale) (Trace.off x) ∙ pres1 (snd scale)

      suspended : (x : π' 25 (S₊∙ 9)) → isInKer test (fst E₉ x)
      suspended x = T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (fst read) (cong (fst (compGroupHom E₉ post)) (sym t)
          ∙ sym (Post.natural 23 7 6 (η 4) 2 v))
        ∙ double (fst (π'∘∙Hom 23 (η 4)) v) }) (Lower.onto x)

      third : (x : fst (Stem.G 3 10)) → isInKer top x
      third x = let k = pos (fst (invEq (fst (third-stem 10)) x))
        in cong (fst top) (sym (C.generates x)) ∙ homPresℤ· top C.generator k
          ∙ cong (k ℤ[ U ]·_) (cong (fst top) (third-stem-at-one 10)
            ∙ sym (Post.natural 21 14 11 (ν 7) 3 ∣ σ 6 ∣₂)
            ∙ cong (fst (iterate 21 11 3)) (NullHopf.other-order MarkedNullHopf.full)
            ∙ pres1 (snd (iterate 21 11 3))) ∙ rUnitℤ· U k

      upper : (x : fst (Stem.G 3 10)) →
        isInKer (compGroupHom D.E₈ (compGroupHom pre read)) (fst (π'∘∙Hom 17 projection) x)
      upper = S.elim (λ _ → S.isSetPathImplicit) λ g →
        let f = π'∘∙Hom 24 projection
        in cong (fst read) (sym (Post.natural 24 17 7 (projection ∘∙ g) 1 ∣ σ 9 ∣₂))
          ∙ triangle _ ∙ cong (fst (compGroupHom H₈ scale))
            (cong ∣_∣₂ (∘∙-assoc projection g (σ 9)) ∙ cong (fst f) (third ∣ g ∣₂) ∙ pres1 (snd f))
          ∙ pres1 (snd (compGroupHom H₈ scale))

      lower : (x : fst (D.A 7)) → isInKer (compGroupHom D.E₈ (compGroupHom pre read)) (fst E x)
      lower = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong (fst read) (sym (Post.natural 23 16 6 g 2 ∣ σ 8 ∣₂)) ∙ double ∣ g ∘∙ σ 8 ∣₂

      sigma : (x : fst (D.A 9)) → isInKer (compGroupHom pre read) x
      sigma x = T.rec (S.squash₂ _ _) (λ { (y , p) →
        let e = fst (Oct.splitting 16)
            a , b = invEq e y
            f = compGroupHom D.E₈ (compGroupHom pre read)
        in cong (fst (compGroupHom pre read)) (sym p)
          ∙ cong (fst f) (sym (secEq e y) ∙ Oct.formula 16 a b)
          ∙ pres· (snd f) _ _ ∙ cong₂ B._·_ (upper a) (lower b) ∙ B.·IdL _ }) (D.onto-eight x)

    module V = Chart 239 (Stem.G 7 10) (seventh-stem 10)
    abstract
      whitehead : (x : fst (Stem.G 7 10)) → isInKer test (fst P₁₀ x)
      whitehead x = let f = compGroupHom P₁₀ test
                        k = pos (fst (invEq (fst (seventh-stem 10)) x))
                        w = Ten.J.W.w
        in cong (fst f) (sym (V.generates x)) ∙ homPresℤ· f V.generator k
          ∙ cong (k ℤ[ U ]·_) (cong (fst f) (seventh-stem-at-one 10)
            ∙ cong (fst read) (cong ∣_∣₂ (sym (∘∙-assoc (η 6) w (σ 10))))
            ∙ sigma ∣ η 6 ∘∙ w ∣₂) ∙ rUnitℤ· U k

      killed : (x : π' 26 (S₊∙ 10)) → isInKer E₁₀ x → isInKer test x
      killed x t = T.rec (S.squash₂ _ _) (λ { (b , p) → cong (fst test) (sym p) ∙ whitehead b })
        (SixteenNineExact.kernel x t)

    module Q = JamesDifferential.Along.Onto E₁₀ test killed SixteenNineExact.onto
    abstract
      generator : isInKer Q.hom Line.generator
      generator = cong (fst Q.hom) (sym SixteenMiddle.projects) ∙ Q.triangle _ ∙ suspended _

  abstract
    off : (x : π' 26 (S₊∙ 10)) → isInKer read (fst (π'∘∙Hom 25 (η 6)) x)
    off x = sym (Q.triangle x) ∙ Sum.rec
      (λ p → cong (fst Q.hom) p ∙ pres1 (snd Q.hom))
      (λ p → cong (fst Q.hom) p ∙ generator) (Line.cases (fst E₁₀ x))

private module NineteenSigmaEta where
  -- η and σ commute on S¹⁰. Moving η twice identifies the right
  -- composite in ⟨η₉,σ²₁₀,η₂₄⟩ with the suspension of the left one.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (η)
  open import SuspensionComposition using (iterate; module Post)
  open import ReadSuspensions using (on-map)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import EtaSigma
  open import NineteenSixToda using (right; h)
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    E = suspMapπ'Hom {A = S₊∙ 9} 23
    abstract
      commute : ∣ η 7 ∘∙ σ 2 ∣₂ ≡ ∣ σ 1 ∘∙ η 14 ∣₂
      commute = EtaSigma.commute

      higher : ∣ η 14 ∘∙ σ 9 ∣₂ ≡ ∣ σ 8 ∘∙ η 21 ∣₂
      higher = sym (Post.natural 17 10 9 (η 7) 7 ∣ σ 2 ∣₂)
        ∙ cong (fst (iterate 17 9 7)) commute ∙ Post.natural 17 16 9 (σ 1) 7 ∣ η 14 ∣₂

      pair : h ≡ σ 1 ∘∙ σ 8
      pair = suspend-composite-at 15 22 (σ 0) (σ 7)

      step : fst E ∣ η 6 ∘∙ h ∣₂ ≡ ∣ h ∘∙ η 21 ∣₂
      step = cong ∣_∣₂ (suspend-composite-at 9 23 (η 6) h
        ∙ cong (η 7 ∘∙_) (cong (suspMap 23) pair ∙ suspend-composite-at 16 23 (σ 1) (σ 8))
        ∙ sym (∘∙-assoc (η 7) (σ 2) (σ 9)))
        ∙ cong (ST.map (_∘∙ σ 9)) commute
        ∙ cong ∣_∣₂ (∘∙-assoc (σ 1) (η 14) (σ 9))
        ∙ cong (ST.map (σ 1 ∘∙_)) higher
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (σ 1) (σ 8) (η 21)) ∙ cong (_∘∙ η 21) (sym pair))

  abstract
    exists : T.∥ h ∘∙ η 21 ≡ const∙ _ _ ∥₁
    exists = Iso.fun ST.PathIdTrunc₀Iso (sym step ∙ cong (fst E) right ∙ pres1 (snd E))

private module NineteenSigmaTrack where
  -- A specified component of ησ² after twelve ordinary suspensions,
  -- and the two cyclic labels on the stable torsor of nullhomotopies.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (η)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import SuspensionComposition using (S; module Along; raise)
  open import JoinInterchange using (normalize-many)
  open import OddSquareTrack using (compose)
  import EvenTrackObservation
  import SelectedOddSquare

  h = suspMap 22 (σ 0 ∘∙ σ 7)
  module A = EvenTrackObservation.At (η 6) h
  private
    open Along using (ordinary)
    shift : (k n : ℕ) → k + (7 + n) ≡ (k + 7) + n
    shift zero n = refl
    shift (suc k) n = cong suc (shift k n)
    adjust : (k n : ℕ) → k + (2 + n) ≡ suc (suc (k + n))
    adjust zero n = refl
    adjust (suc k) n = cong suc (adjust k n)
    abstract
      raised : (k : ℕ) → PathP (λ i → S (adjust k 14 i) →∙ S (adjust k 7 i))
        (raise 16 9 k (σ 1)) (σ (suc k))
      raised zero = refl
      raised (suc k) i = suspMap (adjust k 14 i) (raised k i)

      combine : (k : ℕ) (u : S 16 →∙ S 9) →
        PathP (λ i → S (shift k 16 i) →∙ S (shift k 9 i))
          (ordinary 23 16 k (ordinary 16 9 7 u)) (ordinary 16 9 (k + 7) u)
      combine zero u = refl
      combine (suc k) u i = suspFun∙ (fst (combine k u i))

      lift-pair : (a b c k : ℕ) (u : S b →∙ S c) (v : S a →∙ S b) →
        ordinary a c k (u ∘∙ v) ≡ ordinary b c k u ∘∙ ordinary a b k v
      lift-pair a b c zero u v = refl
      lift-pair a b c (suc k) u v = cong (λ z → suspFun∙ (fst z)) (lift-pair a b c k u v)
        ∙ compose (fst (ordinary b c k u)) (fst (ordinary a b k v))

      pair : h ≡ σ 1 ∘∙ σ 8
      pair = suspend-composite-at 15 22 (σ 0) (σ 7)

    module Square (u : S 9 →∙ S 8) (f : S 16 →∙ S 9) (g : S 23 →∙ S 16)
      (v : S 23 →∙ S 9) (p : v ≡ f ∘∙ g) (q : ordinary 16 9 7 f ≡ g) where
      module B = EvenTrackObservation.At u v
      module M = SelectedOddSquare.At f
      abstract
        same : B.R 10 ≡ M.square
        same = cong (ordinary 23 9 10) p ∙ lift-pair 23 16 9 10 f g
          ∙ cong (M.lower ∘∙_) (cong (ordinary 23 16 10) (sym q) ∙ combine 10 f)

        align : B.R 12 ≡ suspFun∙ (fst M.product)
        align = cong (λ z → suspFun∙ (fst (suspFun∙ (fst z)))) same

        choose : B.Component 12
        choose = ST.map (cong (B.F 12 ∘∙_) align ∙_) (M.chosen (B.F 12))

  abstract
    origin : A.Component 12
    origin = Square.choose (η 6) (σ 1) (σ 8) h pair (normalize-many 16 9 7 (σ 1) ∙ raised 7)

private module NineteenTraceAfter where
  -- The octonionic trace commutes with precomposition by η.
  -- Both classes are evaluated after desuspending to S⁸. On the
  -- target, the factor three disappears since η has order two.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import BS3OctonionicProjection using (projection)
  open import LowProducts using (η)
  open import MuProduct using (module Right)
  open import SeventeenEightKernel using (U; H₈; off)
  open import SeventeenEighthPassage using (A₈; E₈; A₉)
  open import SixteenEighthPassage using (onto)
  open import SixteenNinthTrace using (module O; module H; A₇; E²; invisible)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import OctonionicSplitting
  import OctonionicTrace
  open IsGroupHom
  open S using (∣_∣₂)

  pre = Right.by-η (S₊∙ 9) 22
  side = Right.by-η (S₊∙ 8) 21
  test = Right.by-η (S₊∙ 15) 21

  module Given (read : GroupHom A₉ U)
      (triangle : (x : fst A₈) → fst read (fst E₈ x) ≡ pos 3 ℤ[ U ]· fst H₈ x) where
    private
      module B = GroupStr (snd U)
      module V = OctonionicTrace.At 23
      lhs = compGroupHom pre read
      rhs = compGroupHom H.hom test
      e = fst O.e

      abstract
        shift : (x : fst O.A₈) → fst pre (fst O.E₈ x) ≡ fst E₈ (fst side x)
        shift = S.elim (λ _ → S.isSetPathImplicit) λ u →
          sym (cong ∣_∣₂ (suspend-composite-at 23 24 u (η 21)))

        upper : (x : fst O.U) → fst side (fst O.put x) ≡ fst V.put (fst test x)
        upper = S.elim (λ _ → S.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc projection u (η 21))

        lower-axis : (x : fst A₇) → isInKer H₈ (fst side (fst O.E₇ x))
        lower-axis = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong (fst H₈) (sym (cong ∣_∣₂ (suspend-composite-at 22 23 u (η 20))))
            ∙ off ∣ u ∘∙ η 20 ∣₂

        head : (x : fst O.U) → fst lhs (fst O.put₉ x) ≡ fst rhs (fst O.put₉ x)
        head x = cong (fst read) (shift (fst O.put x)) ∙ triangle (fst side (fst O.put x))
          ∙ cong (pos 3 ℤ[ U ]·_) (cong (fst H₈) (upper x) ∙ V.head (fst test x))
          ∙ cong (fst test x B.·_) (Right.twice (S₊∙ 15) 21 x)
          ∙ B.·IdR _ ∙ sym (cong (fst test) (H.section x))

        tail : (x : fst A₇) → fst lhs (fst E² x) ≡ fst rhs (fst E² x)
        tail x = cong (fst read) (shift (fst O.E₇ x)) ∙ triangle (fst side (fst O.E₇ x))
          ∙ cong (pos 3 ℤ[ U ]·_) (lower-axis x)
          ∙ B.·IdL _ ∙ B.·IdL _ ∙ B.·IdL _
          ∙ sym (cong (fst test) (invisible x) ∙ pres1 (snd test))

        coordinates : (x : fst O.U) (z : fst A₇) →
          fst lhs (fst O.E₈ (fst e (x , z))) ≡ fst rhs (fst O.E₈ (fst e (x , z)))
        coordinates x z =
          let f = compGroupHom O.E₈ lhs
              g = compGroupHom O.E₈ rhs
              p = OctonionicSplitting.formula 22 x z
          in cong (fst f) p ∙ pres· (snd f) (fst O.put x) (fst O.E₇ z)
            ∙ cong₂ B._·_ (head x) (tail z)
            ∙ sym (cong (fst g) p ∙ pres· (snd g) (fst O.put x) (fst O.E₇ z))

        chart : (y : fst O.A₈) → fst lhs (fst O.E₈ y) ≡ fst rhs (fst O.E₈ y)
        chart y = subst (λ u → fst lhs (fst O.E₈ u) ≡ fst rhs (fst O.E₈ u))
          (secEq e y) (coordinates (fst (invEq e y)) (snd (invEq e y)))

    abstract
      natural : (x : π' 25 (S₊∙ 9)) → fst read (fst pre x) ≡ fst test (fst H.hom x)
      natural x = T.rec (B.is-set _ _) (λ { (v , t) →
        cong (fst lhs) (sym t) ∙ chart v ∙ cong (fst rhs) t }) (onto x)

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import StableStems.Range using (module Stem)
open import SuspendedClasses using (normalize)
open import LowProducts using (η; ν)
open import SeventeenEightKernel using (U)
open NineteenEtaTrace using (read; triangle; off)
open import SixteenMiddle using (sixteen-elements)
open import NineteenSixToda using (module Bracket; right; h)
open NineteenSigmaTrack using (module A; origin)
import HigherStems.TodaNullVariation as V
import TodaTrackObservation

import NineteenTraceKernel as K
import TenthComplete
open ST using (∣_∣₂)

module At (labels : fst (Stem.G 16 3) ≃ Fin 4) where
  private
    module R = TodaTrackObservation.For (η 6) h (η 21) read off
    module O = R.Using NineteenSigmaEta.exists
    module M = JointTrackSelection.At (η 6 ∘∙ h) (A.F 12 ∘∙ A.R 12)
      (16 , T.∣ invEquiv (compEquiv (SumFin≃Fin 16) sixteen-elements) ∣₁)
      (Iso.fun ST.PathIdTrunc₀Iso right) (A.suspend 12) origin labels
      O.value-at (GroupStr.is-set (snd U)) (invEquiv (fst (TenthComplete.stable 3)))
    module H = NineteenTraceAfter.Given read triangle
    module D = V.For (ν 1) (η 6) h
  open M public using (Selected; attained)

  abstract
    stable : (p q : Selected) → isInKer K.stable (A.δ 0 (fst p) (fst q))
    stable p q = A.Pair.kernel (fst p) (fst q) 6 (M.upper p q)

    test : (p q : Selected) → isInKer K.test (A.δ 0 (fst p) (fst q))
    test p q = sym (H.natural (A.δ 0 (fst p) (fst q)))
      ∙ cong (fst read) (cong ∣_∣₂ (cong (D.right-difference (fst p) (fst q) ∘∙_)
        (sym (normalize 24 (η 21))))) ∙ O.kernel (fst p) (fst q) (M.lower p q)

    same : K.Suspended → (z : Bracket.LeftNull) → (p q : Selected) →
      Bracket.value (z , fst p) ≡ Bracket.value (z , fst q)
    same suspended z p q = D.right-variation z (fst p) (fst q)
      (K.Given.kernel suspended (A.δ 0 (fst p) (fst q)) (stable p q) (test p q))
