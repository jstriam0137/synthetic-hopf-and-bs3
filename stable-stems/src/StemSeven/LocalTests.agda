{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LocalTests where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
import StemSeven.TorsionTransfer as TT

private
  module PrimeNecessary where
    -- Recover the two small-kernel bounds and a class of order three
    -- from a chart. On residues killed by 32 the projection 225 acts
    -- as the identity, and on residues killed by 9 the same holds for 160.
    open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
    open import Cubical.Data.Nat using (ℕ; suc; _·_; _≡ᵇ_; ≡→≡ᵇ; ≡ᵇ→≡; snotz)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; not; _or_)
    open import Cubical.Relation.Nullary.Base using (¬_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin)
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.FiniteFamilyBound using (Bound)
    open import StemSeven.Residues using (all; each; reduce)

    private
      R = ℤGroup/ 240
      module Z = GroupStr (snd R)
      open IsGroupHom

      apply : (a b : Bool) → Bool→Type (not a or b) → Bool→Type a → Bool→Type b
      apply true b p _ = p

      module Check (n p k : ℕ) where
        d = suc n
        code : Fin 240 → Fin d
        code i = ℤ→Fin n (pos (fst i))

        killed hit good : ℕ → Bool
        killed r = ((p · r) mod 240) ≡ᵇ 0
        hit r = ((k · (r mod d)) mod 240) ≡ᵇ r
        good r = not (killed r) or hit r

        Valid = Bool→Type (all 240 good)

        recover : Valid → (i : Fin 240) → pos p ℤ[ R ]· i ≡ Z.1g →
          (k · fst (code i)) mod 240 ≡ fst i
        recover valid i eq = ≡ᵇ→≡ (apply (killed (fst i)) (hit (fst i)) (each 240 good valid i)
          (≡→≡ᵇ (sym (reduce 239 i p) ∙ cong fst eq)))

    module On (A : Group₀) (comm : TT.Comm A) (chart : GroupEquiv (ℤGroup/ 240) A) where
      module L = TT.Torsion A comm
      private
        module H = GroupStr (snd A)
        f = GroupEquiv→GroupHom chart
        g = GroupEquiv→GroupHom (invGroupEquiv chart)
        back = invEq (fst chart)

        module At (n p k : ℕ) (valid : Check.Valid n p k) where
          open Check n p k

          read : fst (L.group p) → Fin d
          read x = code (back (fst x))

          recover' : (x : fst (L.group p)) → (k · fst (read x)) mod 240 ≡ fst (back (fst x))
          recover' (x , e) = recover valid (back x)
            (sym (homPresℤ· g x (pos p)) ∙ cong back e ∙ pres1 (snd g))

          sound : (x y : fst (L.group p)) → read x ≡ read y → x ≡ y
          sound x y e = kerGroup≡ (L.scale p) (sym (secEq (fst chart) (fst x))
            ∙ cong (fst f) (toℕ-injective {k = 240} (sym (recover' x)
              ∙ cong (λ i → (k · fst i) mod 240) e ∙ recover' y)) ∙ secEq (fst chart) (fst y))

          bound : Bound d (fst (L.group p))
          bound l v = T.∣ (λ i → read (v i)) , (λ i j → sound (v i) (v j)) ∣₁

        a : Fin 240
        a = 80 , tt

      element : fst A
      element = fst f a

      abstract
        binary : Bound 16 (fst (L.group 32))
        binary = At.bound 15 32 225 tt

        ternary : Bound 3 (fst (L.group 9))
        ternary = At.bound 2 9 160 tt

        period : pos 3 ℤ[ A ]· element ≡ H.1g
        period = sym (homPresℤ· f a (pos 3)) ∙ cong (fst f)
          (toℕ-injective {k = 240} (reduce 239 a 3)) ∙ pres1 (snd f)

        nonzero : ¬ element ≡ H.1g
        nonzero p = snotz (cong fst (sym (retEq (fst chart) a)
          ∙ cong back (p ∙ sym (pres1 (snd f))) ∙ retEq (fst chart) Z.1g))

private
  module PrimeSufficient where
    -- The two small kernel bounds sharpen the global exponent to 240.
    -- This works before obtaining any lower bound at three.
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    open import StemThree.FiniteFamilyBound using (Bound)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.StableSplit using (Period)
    import StemSeven.SmallKernel as Reduce
    import StemSeven.Combine as Combine
    import StemSeven.Cyclic240 as Cyclic

    private
      grow : ℕ → ℕ → ℕ → ℕ
      grow m p 0 = m
      grow m p (suc n) = grow m p n · p

    module On (A : Group₀) (comm : TT.Comm A) (exp : Period A 2211840) where
      private
        module H = GroupStr (snd A)
        module L = TT.Torsion A comm
        module R = Reduce.On A comm
        act : ℕ → fst A → fst A
        act n a = pos n ℤ[ A ]· a

        shrink : (m p : ℕ) → ((a : fst A) → act (m · p) a ≡ H.1g → act m a ≡ H.1g) →
          (n : ℕ) (a : fst A) → act (grow m p n) a ≡ H.1g → act m a ≡ H.1g
        shrink m p step 0 a h = h
        shrink m p step (suc n) a h = step a (multiply A a m p
          ∙ shrink m p step n (act p a) (sym (multiply A a (grow m p n) p) ∙ h))

      module Given (b : Bound 16 (fst (L.group 32))) (t : Bound 3 (fst (L.group 9))) where
        abstract
          at-two : Period A 2160
          at-two a = multiply A a 16 135 ∙ shrink 16 2 (R.halve b) 10 (act 135 a)
            (sym (multiply A a 16384 135) ∙ exp a)

          at-three : Period A 245760
          at-three a = multiply A a 3 81920 ∙ shrink 3 3 (R.third t) 2 (act 81920 a)
            (sym (multiply A a 27 81920) ∙ exp a)

          exact-bound : Period A 240
          exact-bound a = multiply A a 3 80 ∙ shrink 3 3 (R.third t) 2 (act 80 a)
            (sym (multiply A a 27 80) ∙ at-two a)

        module With (size : Bound 240 (fst A))
          (x : fst A) (nx : ¬ act 120 x ≡ H.1g) where
          module GivenThree (y z : fst A)
            (p : act 3 y ≡ H.1g) (ny : ¬ y ≡ H.1g)
            (q : act 5 z ≡ H.1g) (nz : ¬ z ≡ H.1g) where

            private
              py : act 120 y ≡ H.1g
              py = multiply A y 40 3 ∙ cong (act 40) p ∙ rUnitℤ· A (pos 40)
              pz : act 120 z ≡ H.1g
              pz = multiply A z 24 5 ∙ cong (act 24) q ∙ rUnitℤ· A (pos 24)
              dy : ¬ act 40 y ≡ H.1g
              dy e = ny (sym (snd (TT.inverse 3 40 1 13 refl) A y p)
                ∙ cong (act 1) e ∙ rUnitℤ· A (pos 1))
              dz : ¬ act 24 z ≡ H.1g
              dz e = nz (sym (snd (TT.inverse 5 24 4 19 refl) A z q)
                ∙ cong (act 4) e ∙ rUnitℤ· A (pos 4))
            open Combine.On A comm x y z (exact-bound x) py pz nx dy dz size public
              using (generator; equivalence; at-one)

          module Specified (u : ¬ act 80 x ≡ H.1g) (v : ¬ act 48 x ≡ H.1g) where
            private
              module C = Cyclic.Generated A x (exact-bound x) nx u v
            chart : GroupEquiv (ℤGroup/ 240) A
            chart = C.equivalence size
            at-one : fst (fst chart) (1 , tt) ≡ x
            at-one = C.at-one size

private
  module PrimeCriterion where
    -- Isolate three small pieces of information in the stable group.
    -- The witness at three may be any stable element of order three.
    open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
    open import Cubical.Foundations.HLevels using (isProp×)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_; isProp¬)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
    open import StemSeven.StableSplit using (Period)

    module On (A : Group₀) (comm : TT.Comm A) where
      private
        module H = GroupStr (snd A)
        module L = TT.Torsion A comm
      Binary = Bound 16 (fst (L.group 32))
      Ternary = Bound 3 (fst (L.group 9))
      Class₃ = Σ[ y ∈ fst A ] (pos 3 ℤ[ A ]· y ≡ H.1g) × (¬ y ≡ H.1g)
      Conditions₃ = Binary × Ternary × T.∥ Class₃ ∥₁
      Chart = GroupEquiv (ℤGroup/ 240) A

      abstract
        unique : isProp Conditions₃
        unique = isProp× (isPropBound 16 _) (isProp× (isPropBound 3 _) T.squash₁)

        necessary : Chart → Binary × Ternary × Class₃
        necessary c = R.binary , R.ternary , R.element , R.period , R.nonzero
          where
          module R = PrimeNecessary.On A comm c

      module From (exp : Period A 2211840)
        (size : Binary → Ternary → Bound 240 (fst A))
        (x : fst A) (nx : ¬ pos 120 ℤ[ A ]· x ≡ H.1g)
        (z : fst A) (q : pos 5 ℤ[ A ]· z ≡ H.1g) (nz : ¬ z ≡ H.1g) where
        private
          module U = PrimeSufficient.On A comm exp
        module Bounded (b : Binary) (t : Ternary) where
          open U.Given b t public using (exact-bound; at-two; at-three)
          private
            module W = U.Given.With b t (size b t) x nx
          module Start (a : Class₃) = W.GivenThree (fst a) z (fst (snd a)) (snd (snd a)) q nz

          abstract
            group : Class₃ → Chart
            group = Start.equivalence

            specified : (¬ pos 80 ℤ[ A ]· x ≡ H.1g) × (¬ pos 48 ℤ[ A ]· x ≡ H.1g) →
              Σ[ e ∈ Chart ] fst (fst e) (1 , tt) ≡ x
            specified (u , v) = W.Specified.chart u v , W.Specified.at-one u v

        abstract
          criterion : T.∥ Chart ∥₁ ≃ Conditions₃
          criterion = propBiimpl→Equiv T.squash₁ unique (T.rec unique recover)
            (λ { (b , t , a) → T.map (Bounded.group b t) a })
            where
            recover : Chart → Conditions₃
            recover e = let b , t , a = necessary e in b , t , T.∣ a ∣₁

-- With the five-primary chart in hand the remaining group tests
-- can be stated entirely in terms of small torsion in the spectrum.
open import Cubical.Foundations.Equiv using (_≃_; secEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.StableTorsion using (module Stable)
open import StemSeven.StableSplit using (Period)
open import StemSeven.Client using (OddTests; AtOne; unique; necessary)
import StemSeven.StableBounds as B

private
  module H = GroupStr (snd K)
  f = GroupEquiv→GroupHom bridge
  g = GroupEquiv→GroupHom (invGroupEquiv bridge)
  open IsGroupHom

  comm : TT.Comm K
  comm x y = sym (secEq (fst bridge) _) ∙ cong (fst f)
    (pres· (snd g) x y ∙ π'-comm 14 {A = S₊∙ 9} (fst g x) (fst g y)
    ∙ sym (pres· (snd g) y x)) ∙ secEq (fst bridge) _

module C = PrimeCriterion.On K comm
open C public using (Binary; Ternary; Class₃; Conditions₃)

Split = GroupEquiv (DirProd (ℤGroup/ 5) (DirProd (Stable.group 27) (Stable.group 16384))) K

module From (decomposition : Split) (exp : Period K 2211840)
  (x : fst K) (nx : ¬ pos 120 ℤ[ K ]· x ≡ H.1g)
  (z : fst K) (q : pos 5 ℤ[ K ]· z ≡ H.1g) (nz : ¬ z ≡ H.1g) where

  private
    module U = C.From exp (B.stable-size decomposition) x nx z q nz
  open U public using (module Bounded) renaming (criterion to abstract-iff)

  Upper = Binary × Ternary
  Marked = Upper × OddTests K x

  abstract
    sufficient : Binary → Ternary → Class₃ → C.Chart
    sufficient = U.Bounded.group

    annihilator : Binary → Ternary → Period K 240
    annihilator = U.Bounded.exact-bound

    marked : Marked → AtOne K x
    marked ((b , t) , p) = U.Bounded.specified b t p

    marked-iff : AtOne K x ≃ Marked
    marked-iff = propBiimpl→Equiv (unique K x)
      (isProp× (isProp× (isPropBound 16 _) (isPropBound 3 _)) (isProp× (isProp¬ _) (isProp¬ _)))
      (λ p → let b , t , _ = C.necessary (fst p) in (b , t) , necessary K x p) marked
