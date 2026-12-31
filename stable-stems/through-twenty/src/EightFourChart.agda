{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightFourChart where

-- A small quotient detected by fourth multiples controls the
-- correction of the second generator. The character detects its
-- independence before any enumeration of the source is available.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; Im; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; image-via)
open import StemThree.BoundExhaustion using (exhausts)
open import CyclicDyadic using (module Powers)
open import CyclicDyadicPair using (Independent; module Pair)
open IsGroupHom

module P = Pair 2 1 6 2 refl refl
Mark : (G : Group₀) → fst G → Type₀
Mark G x = Σ[ e ∈ GroupEquiv P.C G ] fst (fst e) ((1 , tt) , (0 , tt)) ≡ x

module Compare {G H : Group₀} (d : GroupHom G H) (bound : ImageBound 2 (fst d)) (x : fst G)
  (live : ¬ isInKer d x) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    f : Fin 2 → Im d
    f (0 , _) = B.1g , T.∣ A.1g , pres1 (snd d) ∣₁
    f (1 , _) = fst d x , T.∣ x , refl ∣₁
    f (2 , ())
    inj : (i j : Fin 2) → f i ≡ f j → i ≡ j
    inj (0 , _) (0 , _) p = refl
    inj (1 , _) (1 , _) p = refl
    inj (0 , _) (1 , _) p = Empty.rec (live (sym (cong fst p)))
    inj (1 , _) (0 , _) p = Empty.rec (live (cong fst p))
    inj (2 , ()) _ _
    inj _ (2 , ()) _
    small : Bound 2 (Im d)
    small l g = T.map (λ { (v , t) → v , λ i j p → Σ≡Prop (λ _ → T.squash₁) (t i j p) })
      (image-via {A = Im d} fst (fst d) snd bound l g)
  abstract
    cases : (y : fst G) → T.∥ isInKer d y ⊎ (fst d y ≡ fst d x) ∥₁
    cases y = T.map (λ { ((0 , _) , t) → inl (sym (cong fst t))
      ; ((1 , _) , t) → inr (sym (cong fst t)) ; ((2 , ()) , t) })
      (exhausts small f (λ {i} {j} → inj i j) (fst d y , T.∣ y , refl ∣₁))

module At {G H : Group₀} (comm : Comm G) (χ : GroupHom G H)
  (killed : (x : fst G) → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G) → isInKer χ x)
  (bound : Bound 32 (fst G)) (small : ImageBound 2 (pos 4 ℤ[ G ]·_))
  (x : fst G) (p : pos 8 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
  (live : ¬ (pos 4 ℤ[ G ]· x ≡ GroupStr.1g (snd G))) (dead : isInKer χ x) where
  open Powers G
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    two = Torsion.scale G comm 2
    four = Torsion.scale G comm 4
    module C = Compare four small x live
    abstract
      same : (u v : fst G) → scalar 2 u ≡ scalar 2 v → isInKer χ u → isInKer χ v
      same u v q r = sym (B.·IdR _) ∙ cong (fst χ v B.·_) (sym (presinv (snd χ) u
        ∙ cong B.inv r ∙ GroupTheory.inv1g H)) ∙ sym (pres· (snd χ) v (A.inv u))
        ∙ killed (v A.· A.inv u) (pres· (snd two) v (A.inv u)
          ∙ cong₂ A._·_ (sym q) (presinv (snd two) u) ∙ A.·InvR _)

      independent : (y : fst G) → pos 4 ℤ[ G ]· y ≡ A.1g → ¬ isInKer χ y → Independent G 2 1 x y
      independent y t nz = (sym (read 3 x) ∙ p) , (sym (read 2 y) ∙ t) ,
        (λ q → live (read 2 x ∙ q)) , (λ q → nz (killed y (read 1 y ∙ q))) ,
        λ q → nz (same (D 1 x) y (read 1 (D 1 x) ∙ q ∙ sym (read 1 y))
          (pres· (snd χ) x x ∙ cong₂ B._·_ dead dead ∙ B.·IdR _))

      make : (y : fst G) → pos 4 ℤ[ G ]· y ≡ A.1g → ¬ isInKer χ y → Mark G x
      make y t nz = let module F = P.With G comm x y (independent y t nz)
        in F.chart bound , F.first

  abstract
    chart : (y : fst G) → ¬ isInKer χ y → T.∥ Mark G x ∥₁
    chart y nz = T.map (Sum.rec (λ t → make y t nz) (λ q → make (y A.· A.inv x)
      (pres· (snd four) y (A.inv x) ∙ cong₂ A._·_ q (presinv (snd four) x) ∙ A.·InvR _)
      (λ r → nz (sym (B.·IdR _) ∙ cong (fst χ y B.·_) (sym (presinv (snd χ) x
        ∙ cong B.inv dead ∙ GroupTheory.inv1g H)) ∙ sym (pres· (snd χ) y (A.inv x)) ∙ r)))) (C.cases y)
