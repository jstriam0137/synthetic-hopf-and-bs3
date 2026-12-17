{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KleinKernel where

-- A kernel detected in two steps. The first map kills the first
-- involution and separates the second. A cyclic quotient then splits
-- as soon as its generator has a lift of the prescribed period.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (combine)
open IsGroupHom

Klein = DirProd (ℤGroup/ 2) (ℤGroup/ 2)

module Split {G J Y : Group₀} (comm : Comm G) (h : GroupHom G J) (f : GroupHom G Y)
  (u v : fst G) (pu : pos 2 ℤ[ G ]· u ≡ GroupStr.1g (snd G))
  (pv : pos 2 ℤ[ G ]· v ≡ GroupStr.1g (snd G))
  (nz : ¬ (u ≡ GroupStr.1g (snd G))) (live : ¬ isInKer h v)
  (uh : isInKer h u) (uf : isInKer f u) (vf : isInKer f v)
  (inner : (x : fst G) → isInKer h x → T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u) ∥₁)
  (outer : (x : fst G) → isInKer f x → T.∥ isInKer h x ⊎ (fst h x ≡ fst h v) ∥₁) where

  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd J)
    module C = GroupStr (snd Y)
    module U = Generated G u 1 pu
    module V = Generated G v 1 pv
    pair = combine comm U.hom V.hom

    abstract
      first-axis : fst pair (fone , fzero) ≡ u
      first-axis = A.·IdR _ ∙ A.·IdR u

      second-axis : fst pair (fzero , fone) ≡ v
      second-axis = A.·IdL _ ∙ A.·IdR v

      killed : (i : fst Klein) → isInKer f (fst pair i)
      killed (i , j) = pres· (snd f) (U.map i) (V.map j) ∙ cong₂ C._·_
        (homPresℤ· f u (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Y ]·_) uf ∙ rUnitℤ· Y _)
        (homPresℤ· f v (pos (fst j)) ∙ cong (pos (fst j) ℤ[ Y ]·_) vf ∙ rUnitℤ· Y _)
        ∙ C.·IdL _

      mono : isInjective pair
      mono ((0 , _) , (0 , _)) p = ≡-× (toℕ-injective refl) (toℕ-injective refl)
      mono ((1 , _) , (0 , _)) p = Empty.rec (nz (sym first-axis ∙ p))
      mono (i , (1 , _)) p = Empty.rec (live
        (sym (B.·IdL _) ∙ cong₂ B._·_
          (sym (homPresℤ· h u (pos (fst i)) ∙ cong (pos (fst i) ℤ[ J ]·_) uh ∙ rUnitℤ· J _))
          (cong (fst h) (sym (A.·IdR v)))
         ∙ sym (pres· (snd h) (U.map i) (v A.· A.1g)) ∙ cong (fst h) p ∙ pres1 (snd h)))

      covers : (x : fst G) → isInKer h x → isInIm U.hom x
      covers x p = T.map (Sum.rec (λ r → fzero , sym r) (λ r → fone , A.·IdR u ∙ sym r)) (inner x p)

      spans : (x : fst G) → isInKer f x → isInIm pair x
      spans x p = T.rec T.squash₁ (Sum.rec
        (λ r → T.map (λ { (i , t) → (i , fzero) , A.·IdR _ ∙ t }) (covers x r))
        (λ r → T.map (λ { (i , t) → (i , fone) , cong₂ A._·_ t (A.·IdR v)
          ∙ sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL v) ∙ A.·IdR _ })
          (covers (x A.· A.inv v) (pres· (snd h) _ _
            ∙ cong₂ B._·_ r (presinv (snd h) v) ∙ B.·InvR _)))) (outer x p)

    into : GroupHom Klein (kerGroup f)
    fst into i = fst pair i , killed i
    snd into = makeIsGroupHom λ i j → kerGroup≡ f (pres· (snd pair) i j)

  kernel : GroupEquiv Klein (kerGroup f)
  kernel = BijectionIsoToGroupEquiv (bijIso into (λ i p → mono i (cong fst p))
    (λ { (x , p) → T.map (λ { (i , r) → i , kerGroup≡ f r }) (spans x p) }))

  module Cycle (n : ℕ) (e : GroupEquiv (ℤGroup/ suc (suc n)) Y) (g : fst G)
    (period : pos (suc (suc n)) ℤ[ G ]· g ≡ A.1g)
    (mark : fst f g ≡ fst (fst e) fone) where
    private
      D = ℤGroup/ suc (suc n)
      module P = Generated G g (suc n) period
      module L = Chart (suc n) Y e
      total = combine comm pair P.hom

      abstract
        section : (t : fst D) → fst f (P.map t) ≡ fst (fst e) t
        section t = homPresℤ· f g (pos (fst t)) ∙ cong (pos (fst t) ℤ[ Y ]·_) mark
          ∙ cong (λ j → pos (fst j) ℤ[ Y ]· L.generator) (sym (retEq (fst e) t))
          ∙ L.generates _

        projects : (i : fst Klein) (t : fst D) → fst f (fst total (i , t)) ≡ fst (fst e) t
        projects i t = pres· (snd f) _ _ ∙ cong₂ C._·_ (killed i) (section t) ∙ C.·IdL _

        inj : isInjective total
        inj (i , t) p = ≡-× (mono i (sym (A.·IdR _) ∙ cong (fst pair i A.·_)
          (sym (cong P.map q ∙ pres1 (snd P.hom))) ∙ p)) q
          where
          q : t ≡ GroupStr.1g (snd D)
          q = isMono→isInjective (GroupEquiv→GroupHom e)
            (λ {x} {y} r → sym (retEq (fst e) x) ∙ cong (invEq (fst e)) r ∙ retEq (fst e) y) t
            (sym (projects i t) ∙ cong (fst f) p ∙ pres1 (snd f))

        onto : isSurjective total
        onto a = T.∣ (invEq (fst kernel) b , t) ,
          cong (A._· P.map t) (cong fst (secEq (fst kernel) b))
          ∙ sym (A.·Assoc _ _ _) ∙ cong (a A.·_) (A.·InvL _) ∙ A.·IdR _ ∣₁
          where
          t : fst D
          t = invEq (fst e) (fst f a)
          b : Ker f
          b = (a A.· A.inv (P.map t)) , pres· (snd f) _ _ ∙ cong (fst f a C.·_)
            (presinv (snd f) _ ∙ cong C.inv (section t ∙ secEq (fst e) (fst f a))) ∙ C.·InvR _

    chart : GroupEquiv (DirProd Klein D) G
    chart = BijectionIsoToGroupEquiv (bijIso total inj onto)

    abstract
      first : fst (fst chart) ((fone , fzero) , fzero) ≡ u
      first = A.·IdR _ ∙ first-axis

      second : fst (fst chart) ((fzero , fone) , fzero) ≡ v
      second = A.·IdR _ ∙ second-axis

      last : fst (fst chart) ((fzero , fzero) , fone) ≡ g
      last = cong₂ A._·_ (pres1 (snd pair)) (A.·IdR g) ∙ A.·IdL _

      projection : (i : fst Klein) (t : fst D) → fst f (fst (fst chart) (i , t)) ≡ fst (fst e) t
      projection = projects
