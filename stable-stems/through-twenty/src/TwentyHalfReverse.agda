{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyHalfReverse where

-- The two directions of the triple bracket give the same double.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module TwentyHalf where
  -- The two values of ⟨κη,η,ν⟩ have a common double κν².
  -- The precomposition ambiguity comes from stem seventeen, and
  -- the postcomposition ambiguity from the zero fifth stem.

  private module CyclicMarkedInvolution where
    -- Transfer the unique involution in a cyclic subgroup by a
    -- retraction which is faithful on all involutions.
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
    open import DyadicPowers using (dyadic)
    open IsGroupHom

    module At {C K X : Group₀} (binary : GroupHom X K) (put : GroupHom K X)
      (u : fst C) (w : fst X) where
      private
        module A = GroupStr (snd X)
        module B = GroupStr (snd K)
        module M = GroupStr (snd C)

        abstract
          read-back : (e : GroupEquiv C K) (y : fst K) → dyadic K 1 y ≡ B.1g →
            dyadic C 1 (invEq (fst e) y) ≡ M.1g
          read-back e y t = sym (retEq (fst e) (dyadic C 1 z)) ∙ cong (invEq (fst e))
            (pres· (snd e) z z ∙ cong (dyadic K 1) (secEq (fst e) y) ∙ t ∙ sym (pres1 (snd e)))
            ∙ retEq (fst e) M.1g
            where
            z : fst C
            z = invEq (fst e) y

      Chart = Σ[ e ∈ GroupEquiv C K ] fst (fst e) u ≡ fst binary w
      module Given (marked : T.∥ Chart ∥₁)
        (test : (z : fst C) → dyadic C 1 z ≡ M.1g → (z ≡ M.1g) ⊎ (z ≡ u))
        (read : (x : fst X) → dyadic X 1 x ≡ A.1g → fst put (fst binary x) ≡ x)
        (period : dyadic X 1 w ≡ A.1g) where

        abstract
          involutions : (x : fst X) → dyadic X 1 x ≡ A.1g → T.∥ (x ≡ A.1g) ⊎ (x ≡ w) ∥₁
          involutions x p = T.map decide marked
            where
            y : fst K
            y = fst binary x
            back : fst put y ≡ x
            back = read x p
            decide : Chart → (x ≡ A.1g) ⊎ (x ≡ w)
            decide (e , h) with test (invEq (fst e) y)
              (read-back e y (sym (pres· (snd binary) x x)
                ∙ cong (fst binary) p ∙ pres1 (snd binary)))
            ... | inl z = inl (sym back ∙ cong (fst put)
              (sym (secEq (fst e) y) ∙ cong (fst (fst e)) z ∙ pres1 (snd e)) ∙ pres1 (snd put))
            ... | inr z = inr (sym back ∙ cong (fst put)
              (sym (secEq (fst e) y) ∙ cong (fst (fst e)) z ∙ h) ∙ read w period)

  private module TodaDoubleInvariant where
    -- A triple bracket with precomposition ambiguity of exponent two
    -- and trivial postcomposition ambiguity determines its double.
    -- A map doubling the target and killing the first letter forces
    -- this double into the precomposition image.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; π'-comm)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import DyadicPowers using (dyadic)
    import DyadicPowers
    import TodaCoset
    import TodaPreimage
    open ST using (∣_∣₂)
    open IsGroupHom

    module At {m n : ℕ} {Y Z : Pointed₀} (a : Y →∙ Z)
        (g : S₊∙ (suc n) →∙ Y) (h : S₊∙ (suc (suc m)) →∙ S₊∙ (suc n)) where
      module C = TodaCoset.For a g h using (module B; module Read; Coset; G; L; R; post; pre)
      open C using (G; L; R)
      open C.B.K public using (Member; Candidate)
      module A = GroupStr (snd G)
      module B = GroupStr (snd L)
      module D = DyadicPowers.At (Group→AbGroup G (π'-comm (suc m) {A = Z})) using (mul)

      module Given (two : (u : fst L) → dyadic L 1 u ≡ B.1g) (vanish : isContr (fst R)) where
        private
          abstract
            pre : (u : fst L) → dyadic G 1 (fst C.pre u) ≡ A.1g
            pre u = sym (pres· (snd C.pre) u u) ∙ cong (fst C.pre) (two u) ∙ pres1 (snd C.pre)

            post : (u : fst R) → dyadic G 1 (fst C.post u) ≡ A.1g
            post u = cong (dyadic G 1) (cong (fst C.post) (isContr→isProp vanish u (1π' _))
              ∙ pres1 (snd C.post)) ∙ A.·IdR _

        module Read = C.Read (D.mul 1) pre post using (computes; exact; independent; value)
        open Read public using (independent)
        module Along (d : Z →∙ Z) (left : ∣ d ∘∙ a ∣₂ ≡ ∣ const∙ Y Z ∣₂)
            (act : (x : fst G) → fst (π'∘∙Hom (suc (suc m)) d) x ≡ dyadic G 1 x) where
          private module P = TodaPreimage.At.Post a g h d using (factor)
          abstract
            killed : (x : fst G) → Member x → dyadic G 2 x ≡ A.1g
            killed x m = T.rec (ST.squash₂ _ _) (λ { (p , q , t) → T.rec (ST.squash₂ _ _)
              (λ { (u , b) → cong (dyadic G 1) (sym (b ∙ act (C.B.Triple.value p q) ∙ cong (dyadic G 1) t))
                ∙ pre ∣ u ∣₂ }) (P.factor left p q) }) (transport (sym (C.B.agree x)) m)

        module Onto (v : fst L)
            (inv : (z : fst G) → dyadic G 1 z ≡ A.1g → T.∥ (z ≡ A.1g) ⊎ (z ≡ fst C.pre v) ∥₁) where
          private
            abstract
              ambiguity : (z : fst G) → dyadic G 1 z ≡ A.1g → C.Coset A.1g z
              ambiguity z p = T.rec T.squash₁ decide (inv z p)
                where
                decide : (z ≡ A.1g) ⊎ (z ≡ fst C.pre v) → C.Coset A.1g z
                decide (inl t) = T.∣ B.1g , 1π' _ , cong₂ A._·_ (pres1 (snd C.pre))
                  (A.·IdL _ ∙ pres1 (snd C.post)) ∙ A.·IdR _ ∙ sym t ∣₁
                decide (inr t) = T.∣ v , 1π' _ , cong (fst C.pre v A.·_) (A.·IdL _ ∙ pres1 (snd C.post))
                  ∙ A.·IdR _ ∙ sym t ∣₁
          abstract
            exact : (exists : T.∥ Candidate ∥₁) →
              ((x : fst G) → Member x → dyadic G 1 x ≡ fst C.pre v) →
              (x : fst G) → Member x ≡ (dyadic G 1 x ≡ fst C.pre v)
            exact exists double x = Read.exact exists ambiguity x ∙ cong (dyadic G 1 x ≡_) out
              where
              out : Read.value exists ≡ fst C.pre v
              out = T.rec (ST.squash₂ _ _) (λ c → Read.computes exists c ∙ double (fst c) (snd c)) exists

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import DyadicPowers using (module Op)
  import StableLeftPowers
  open import HopfWitnesses using (η₆₁)
  open import NuStarNu using (ν₆₂)
  open import KappaNuSphere using (κν)
  open import KappaNuSquare using (X; κν²; period)
  open import TwentyConeRepresentative using (S)
  open import TwentyHalfProduct public using (κη; marked)
  open import TwentyHalfProduct using (Y; twice)
  open import TwentyBinaryChart using (module P; module M)
  open import VanishingClient using (fifth)
  open import HigherStems.TodaNullVariation using (module SameLeftClass)
  import TwentyHalfDetection as Detection
  import SeventeenExponent
  import DoubledCone

  open ST using (∣_∣₂)

  private
    module A = GroupStr (snd X)
    d = DoubledCone.LevelAt.two 44
    abstract
      first : (a : S₊∙ 61 →∙ S) → ∣ a ∣₂ ≡ κη → ∣ d ∘∙ a ∣₂ ≡ 1π' 61
      first a e = StableLeftPowers.At.twice 15 29 ∣ a ∣₂ ∙ cong (Op.twice Y) e ∙ twice

      action : (x : fst X) → fst (π'∘∙Hom 65 d) x ≡ Op.twice X x
      action = StableLeftPowers.At.twice 20 24

    module Test = CyclicMarkedInvolution.At.Given {C = M.C} P.binary P.put M.middle κν²
      TwentyBinaryChart.marked M.A.classify (λ x p → P.read x T.∣ 1 , p ∣₁) period using (involutions)
    open Test using (involutions)

  module At (a : S₊∙ 61 →∙ S) (e : ∣ a ∣₂ ≡ κη) where
    module C = TodaDoubleInvariant.At a η₆₁ ν₆₂ using (module Given; Candidate; Member)
    open C public using (Member)
    private
      module V = C.Given SeventeenExponent.twice (fifth 54)
        using (module Along; module Onto; independent)
      module D₀ = V.Along d (first a e) action using (killed)
      module U = V.Onto κν involutions using (exact)

      abstract
        arises : T.∥ C.Candidate ∥₁
        arises = T.map (λ { (b , t , y , n , _) → y ,
          SameLeftClass.member b a η₆₁ ν₆₂ (t ∙ sym e) y n }) Detection.exists

    abstract
      long : (x : fst X) → Member x → ¬ (Op.twice X x ≡ A.1g)
      long x m z = T.rec Empty.isProp⊥ (λ { (b , t , y , n , nz) → nz
        (V.independent (y , SameLeftClass.member b a η₆₁ ν₆₂ (t ∙ sym e) y n) (x , m) ∙ z) })
        Detection.exists

      double : (x : fst X) → Member x → Op.twice X x ≡ κν²
      double x m = T.rec (ST.squash₂ _ _) (λ { (inl h) → Empty.rec (long x m h) ; (inr h) → h })
        (involutions _ (D₀.killed x m))

      exact : (x : fst X) → Member x ≡ (Op.twice X x ≡ κν²)
      exact = U.exact arises double

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import SuspensionComposition using (S; raise; iterate)
open import DyadicPowers using (module Op)
open import VanishingClient using (fifth)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import HopfWitnesses using (ν; η₆₁)
open import NuStarNu using (ν₆₂)
open import SuspendedEtaChain using (η₃)
open TwentyHalf using (κη)
import TwentyHalfDetection as Detection
import TwentyHalfMirror as Mirror
import HigherStems.Toda as Toda
import IndexedSuspensions as I
import StableIterate
import SeventeenExponent
import DyadicPowers
import TodaCoset
open ST using (∣_∣₂)
open IsGroupHom

ν₄₆ = raise 6 3 42 ν
η₄₉ = raise 3 2 46 η₃

private
  module A = GroupStr (snd X)
  module D = DyadicPowers.At (Group→AbGroup X (π'-comm 64 {A = S 45}))
  V = π'Gr 65 (S 48)

  abstract
    seventeen : (u : fst V) → Op.twice V u ≡ Op.1g V
    seventeen u = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (Op.twice V) (sym t) ∙ sym (pres· (snd E) v v)
      ∙ cong (fst E) (SeventeenExponent.twice v) ∙ pres1 (snd E) })
      (StableIterate.At.onto 62 45 27 refl 3 u)
      where
      E : GroupHom (π'Gr 62 (S 45)) V
      E = iterate 62 45 3

module At (x : S 17 →∙ S 2) (e : ∣ raise 17 2 43 x ∣₂ ≡ κη) where
  private
    module M = Mirror.At (raise 17 2 12 x) (raise 3 2 7 η₃) (raise 6 3 15 ν)
      using (module Target; D; E; F; G; H; K; compare)
  module C = TodaCoset.For ν₄₆ η₄₉ (raise 17 2 47 x)
  open C.B.K public using (Member)
  private
    module T₀ = M.Target.Result using (law; p; q)
    module Q = TwentyHalf.At (raise 17 2 43 x) e using (Member; double)

    abstract
      F : M.F ≡ raise 17 2 43 x
      F = I.Maps.unpack 60 45 M.F (raise 17 2 43 x) (sym (I.combine 17 2 12 31 x))

      D₁ : M.D ≡ η₆₁
      D₁ = I.Maps.unpack 61 60 M.D η₆₁ (sym (I.combine 3 2 7 51 η₃))

      G : M.G ≡ ν₆₂
      G = I.Maps.unpack 64 61 M.G ν₆₂ (sym (I.combine 6 3 15 43 ν))

      H : M.H ≡ ν₄₆
      H = I.Maps.unpack 48 45 M.H ν₄₆ (sym (I.combine 6 3 15 27 ν))

      E₁ : M.E ≡ η₄₉
      E₁ = I.Maps.unpack 49 48 M.E η₄₉ (sym (I.combine 3 2 7 39 η₃))

      K : M.K ≡ raise 17 2 47 x
      K = I.Maps.unpack 64 49 M.K (raise 17 2 47 x) (sym (I.combine 17 2 12 35 x))

      forward : (t : M.Target.Result) → Q.Member (fst (T₀.p t))
      forward t = transport (λ i → Toda.Bracket.Member (F i) (D₁ i) (G i) (fst (T₀.p t))) (snd (T₀.p t))

      back : (t : M.Target.Result) → Member (fst (T₀.q t))
      back t = transport (λ i → Toda.Bracket.Member (H i) (E₁ i) (K i) (fst (T₀.q t))) (snd (T₀.q t))

      left : ∣ M.F ∘∙ M.D ∣₂ ≡ 1π' 62
      left = cong ∣_∣₂ (cong₂ _∘∙_ F D₁) ∙ T.rec (ST.squash₂ _ _) (λ { (b , t , y , n , _) →
        cong (ST.map (_∘∙ η₆₁)) (e ∙ sym t)
        ∙ T.rec (ST.squash₂ _ _) (λ { ((p , q) , _) → cong ∣_∣₂ p }) n }) Detection.exists

      pre : (u : fst C.L) → Op.twice X (fst C.pre u) ≡ A.1g
      pre u = cong (Op.twice X) (cong (fst C.pre) (isContr→isProp (fifth 39) u (1π' 51))
        ∙ pres1 (snd C.pre)) ∙ A.·IdR _

      post : (u : fst C.R) → Op.twice X (fst C.post u) ≡ A.1g
      post u = sym (pres· (snd C.post) u u) ∙ cong (fst C.post) (seventeen u)
        ∙ pres1 (snd C.post)

    module R = C.Read (D.mul 1) pre post using (independent)
    abstract
      reads : (t : M.Target.Result) → Op.twice X (fst (T₀.q t)) ≡ κν²
      reads t = sym (GroupTheory.invInv X (Op.twice X (fst (T₀.q t))))
        ∙ cong A.inv (sym (presinv (snd (D.mul 1)) (fst (T₀.q t)))
          ∙ cong (Op.twice X) (sym (T₀.law t)) ∙ Q.double (fst (T₀.p t)) (forward t))
        ∙ sym (GroupTheory.invUniqueL X {g = κν²} {h = κν²} period)

  abstract
    double : (y : fst X) → Member y → Op.twice X y ≡ κν²
    double y m = T.rec (ST.squash₂ _ _) (λ t → R.independent (y , m) (fst (T₀.q t) , back t) ∙ reads t)
      (M.compare left)

    long : (y : fst X) → Member y → ¬ (Op.twice X y ≡ Op.1g X)
    long y m z = nonzero (sym (double y m) ∙ z)
