{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteHomotopy where

-- Finite approximations of the space and earlier Postnikov stages
-- let us replace an exponent bound in the next degree by finiteness.
-- In particular, divisibility by any integer ≥ 2 suffices.

open import Cubical.Foundations.Prelude

private module BoundedCoefficients where
  -- A bounded-exponent homotopy group at the first nonzero degree
  -- of a finitely approximated space is finite, constructively.

  private module BoundedFrames where
    -- For a fixed integer m ≥ 2, the finite abelian groups of exponent
    -- dividing m form coefficient frames. A new generator costs a
    -- product with ℤ/m. A new relation costs a cyclic quotient.

    open import Cubical.Data.FinSet.Base using (isFinSet)
    import Cubical.HITs.SetQuotients as Q
    open import Cubical.Algebra.AbGroup.Base

    private module FiniteAbelianQuotient where
      -- Quotienting one finite abelian group by the image of another
      -- preserves finiteness. The equality test is a finite search through
      -- the domain of the relation homomorphism.
      open import Cubical.Data.FinSet.Quotients using (isFinSetQuot)
      open import Cubical.Data.FinSet.DecidablePredicate using (isDecProp∃; isDecProp≡)
      open import Cubical.Relation.Binary.Base using (module BinaryRelation)
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.Algebra.AbGroup.Properties using (_/Im_)
      open import Cubical.Algebra.Group.Properties using (module GroupTheory)
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
      open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
      open import Cubical.Algebra.Group.Subgroup using (isSubgroup; isSubgroupIm)
      open IsGroupHom

      module By {A B : AbGroup ℓ-zero} (f : AbGroupHom A B) where
        module G = AbGroupStr (snd B)
        module P = GroupTheory (AbGroup→Group B)
        module S = isSubgroup (isSubgroupIm f)
        C = B /Im f
        R : fst B → fst B → Type₀
        R x y = isInIm f (x G.- y)

        abstract
          equiv : BinaryRelation.isEquivRel R
          BinaryRelation.isEquivRel.reflexive equiv x =
            subst (isInIm f) (sym (G.+InvR x)) S.id-closed
          BinaryRelation.isEquivRel.symmetric equiv x y r =
            subst (isInIm f) (P.invDistr x (G.- y) ∙ cong (G._+ (G.- x)) (P.invInv y)) (S.inv-closed r)
          BinaryRelation.isEquivRel.transitive equiv x y z r s =
            subst (isInIm f) step (S.op-closed r s)
            where
            step : (x G.- y) G.+ (y G.- z) ≡ x G.- z
            step = G.+Assoc _ _ _ ∙ cong (G._+ (G.- z))
              (sym (G.+Assoc _ _ _) ∙ cong (x G.+_) (G.+InvL _) ∙ G.+IdR _)

          finite : isFinSet (fst A) → isFinSet (fst B) → isFinSet (fst C)
          finite a b = isFinSetQuot (_ , b) R equiv λ x y → isDecProp∃ (_ , a) λ z →
            _ , isDecProp≡ (_ , b) (fst f z) (x G.- y)

        quotient : AbGroupHom B C
        quotient = Q.[_] , makeIsGroupHom (λ _ _ → refl)

        abstract
          zero : (x : fst A) → fst quotient (fst f x) ≡ AbGroupStr.0g (snd C)
          zero x = Q.eq/ _ _ T.∣ x , sym (cong (fst f x G.+_) P.inv1g ∙ G.+IdR _) ∣₁

        module Through {V : AbGroup ℓ-zero} (g : AbGroupHom B V)
          (kills : (x : fst A) → fst g (fst f x) ≡ AbGroupStr.0g (snd V)) where
          private
            module H = AbGroupStr (snd V)
            module U = GroupTheory (AbGroup→Group V)

            agree : (x y : fst B) → R x y → fst g x ≡ fst g y
            agree x y r = T.rec (H.is-set _ _) (λ { (v , t) → U.·CancelR (H.- fst g y)
              (cong (fst g x H.+_) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x (G.- y))
                ∙ cong (fst g) (sym t) ∙ kills v ∙ sym (H.+InvR _)) }) r

          descend : AbGroupHom C V
          fst descend = Q.rec H.is-set (fst g) agree
          snd descend = makeIsGroupHom (Q.elimProp2 (λ _ _ → H.is-set _ _) (pres· (snd g)))

    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_; ≡-×)
    open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
    open import Cubical.Data.FinSet.Properties using (isFinSetFin; EquivPresIsFinSet)
    open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
    open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
    open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using
      (trivGroupHom; idGroupEquiv; makeIsGroupHom; compGroupHom; GroupHom≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.CyclicPower using (module Generated)
    import RefiningSpans

    open IsGroupHom

    module At (n : ℕ) where
      m = 2 + n
      C = ℤAbGroup/ m
      Bound : AbGroup ℓ-zero → Type₀
      Bound A = (x : fst A) → pos m ℤ[ AbGroup→Group A ]· x ≡ AbGroupStr.0g (snd A)

      private
        abstract
          finite : isFinSet (fst C)
          finite = EquivPresIsFinSet (SumFin≃Fin m) isFinSetFin

          period : Bound C
          period = Chart.period (suc n) _ idGroupEquiv

        line : {A : AbGroup ℓ-zero} → Bound A → fst A → AbGroupHom C A
        line {A} b x = Generated.hom (AbGroup→Group A) x (suc n) (b x)

        module More (A : AbGroup ℓ-zero) where
          B = AbDirProd C A
          l : AbGroupHom B C
          l = fst , makeIsGroupHom (λ _ _ → refl)
          r : AbGroupHom B A
          r = snd , makeIsGroupHom (λ _ _ → refl)
          abstract
            bounded : Bound A → Bound B
            bounded b x = ≡-× (homPresℤ· l x (pos m) ∙ period (fst x))
              (homPresℤ· r x (pos m) ∙ b (snd x))

      module In (V : AbGroup ℓ-zero) (b : Bound V) where
        private module G = AbGroupStr (snd V)

        record Frame : Type₁ where
          constructor frame
          field
            space : AbGroup ℓ-zero
            size : isFinSet (fst space)
            bound : Bound space
            read : AbGroupHom space V
        open Frame public
        initial = frame C finite period trivGroupHom
        Arrow : Frame → Frame → Type₀
        Arrow i j = Σ[ h ∈ AbGroupHom (space i) (space j) ] compGroupHom h (read j) ≡ read i

        adjoin : (i : Frame) (v : fst V) →
          Σ[ j ∈ Frame ] Arrow i j × (Σ[ x ∈ fst (space j) ] fst (read j) x ≡ v)
        adjoin (frame A s a f) v = frame M.B (isFinSetΣ (_ , finite) (λ _ → _ , s)) (M.bounded a) next ,
          (((λ x → (0 , tt) , x) , makeIsGroupHom (λ _ _ → refl)) , GroupHom≡ (funExt λ x → G.+IdL _)) ,
          ((1 , tt) , AbGroupStr.0g (snd A)) ,
            cong (G._+ (fst f _)) (G.+IdR v) ∙ cong (v G.+_) (pres1 (snd f)) ∙ G.+IdR v
          where
          module M = More A
          next : AbGroupHom M.B V
          next = addGroupHom M.B V (compGroupHom M.l (line {V} b v)) (compGroupHom M.r f)

        clear : (i : Frame) (x : fst (space i)) → fst (read i) x ≡ G.0g →
          Σ[ j ∈ Frame ] Σ[ h ∈ AbGroupHom (space i) (space j) ] (compGroupHom h (read j) ≡ read i) ×
            (fst h x ≡ AbGroupStr.0g (snd (space j)))
        clear (frame A s a f) x t = frame D.C (D.finite finite s) small
          (D.Through.descend f kills) , D.quotient , GroupHom≡ refl ,
          cong (fst D.quotient) (sym (H.+IdR x)) ∙ D.zero (1 , tt)
          where
          module H = AbGroupStr (snd A)
          l = line {A} a x
          module D = FiniteAbelianQuotient.By {C} {A} l
          module L = AbGroupStr (snd D.C)
          kills : (z : fst C) → fst f (fst l z) ≡ G.0g
          kills z = homPresℤ· f x (pos (fst z)) ∙ cong (pos (fst z) ℤ[ AbGroup→Group V ]·_) t
            ∙ rUnitℤ· (AbGroup→Group V) (pos (fst z))
          small : Bound D.C
          small = Q.elimProp (λ _ → L.is-set _ _) λ z →
            sym (homPresℤ· D.quotient z (pos m)) ∙ cong (fst D.quotient) (a z)

        frames : RefiningSpans.Frames V
        frames = RefiningSpans.frames Frame space read initial clear adjoin

  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Data.FinSet.Base using (isFinSet; isFinSet→isSet; isPropIsFinSet)
  open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
  open import Cubical.Data.FinSet.DecidablePredicate using (isFinSetSub; isDecProp≡)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedFun)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import FiniteApproximations using (Approx)
  open import SplitCoefficients using (Section)
  import SplitCoefficients

  abstract
    retract : {A B : Type₀} (f : A → B) → isFinSet A → Section f → isFinSet B
    retract {A} {B} f a (g , t) = EquivPresIsFinSet
      (isoToEquiv (iso (λ x → f (fst x)) (λ y → g y , cong g (t y)) t
        (λ x → Σ≡Prop (λ _ → isFinSet→isSet a _ _) (snd x))))
      (isFinSetSub (A , a) (λ x → _ , isDecProp≡ (A , a) (g (f x)) x))

  module At (V : AbGroup ℓ-zero) (n : ℕ) {X : Type₀} (small : Approx (3 + n) X)
    (u : X → EM V n) (c : isConnectedFun (2 + n) u) where
    abstract
      finite : (m : ℕ) → BoundedFrames.At.Bound m V → isFinSet (fst V)
      finite m b = T.rec isPropIsFinSet (λ { (i , t) → retract (fst (B.read i)) (B.size i) t })
        (SplitCoefficients.At.recover V B.frames n small u c)
        where module B = BoundedFrames.At.In m V b

open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (zero-≤; suc-≤-suc)
open import Cubical.Data.FinSet.Base using (isFinSet; isPropIsFinSet)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import FirstPostnikov using (projection)
open import FiniteApproximations using (FiniteType; via)
open import FiniteStableGroups using (finite)
open import FinitePostnikov using (Below; Small; module Remove)
open import RelativeMultiple using (Divisible; Killed)
open import GeneratedFrames using (Generated)

import DivisibleExponent

module For (V : AbGroup ℓ-zero) where
  G = AbGroup→Group V
  Bounded : Type₀
  Bounded = T.∥ Σ[ m ∈ ℕ ] Killed (suc m) G ∥₁
  Criterion : Type₀
  Criterion = Bounded → isFinSet (fst V)

  abstract
    divisible : (n : ℕ) → Criterion → Generated V → Divisible (2 + n) G → isFinSet (fst V)
    divisible n c h q = c (DivisibleExponent.At.exponent V n h q)

abstract
  approximate : {A : Type₀} → isFinSet A → FiniteType A
  approximate (k , e) n = T.rec T.squash₁ (λ u →
    via (invEquiv u) (via (invEquiv (SumFin≃Fin k)) (finite k n))) e

private
  module First (n : ℕ) (X : Pointed₀) (c : isConnected (3 + n) (typ X))
    (h : FiniteType (typ X)) where
    V = πAb n X
    module A = AbGroupStr (snd V)
    p = projection (suc n) X c V idGroupEquiv
    module D = BoundedCoefficients.At V (2 + n) (h (5 + n)) (fst (fst p)) (snd p)
    abstract
      bounded : (m : ℕ) → Killed (suc m) (AbGroup→Group V) → isFinSet (fst V)
      bounded zero k = D.finite 0 (λ v → cong (v A.+_) (k v) ∙ k v)
      bounded (suc m) = D.finite m

through : (r n : ℕ) (X : Pointed₀) → isConnected (3 + n) (typ X) →
  FiniteType (typ X) → Below n r X → For.Criterion (πAb (r + n) X)
through zero n X c h b = T.rec isPropIsFinSet (λ { (m , q) → First.bounded n X c h m q })
through (suc r) n X c h b = subst For.Criterion (step r)
  (through r (suc n) R.F R.conn (R.finite (b zero (suc-≤-suc zero-≤)) h) smaller)
  where
  module R = Remove n X c
  step : (j : ℕ) → πAb (j + suc n) R.F ≡ πAb (suc (j + n)) X
  step j = cong (λ z → πAb z R.F) (+-suc j n) ∙ R.higher j
  smaller : Below (suc n) r R.F
  smaller j u = subst Small (sym (step j)) (b (suc j) (suc-≤-suc u))
