{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OrderedBinaryBasis where

-- A finite enumeration and exponent two determine a basis by
-- successive searches, in every positive rank. A specified
-- nonzero class may be retained as the last basis vector.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; <-weaken; <≤-trans; <-^ˡ)
open import Cubical.Data.Sigma using (≃-×; ≡-×; _×_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin using (factorEquiv)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (¬_; EquivPresDiscrete)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import ThreeByThree using (Period)
open import SevenSplit using (C₂)
open import FiniteBinaryAxes using (module Find; module Add; module Full)
open IsGroupHom

Power : ℕ → Group₀
Power zero = C₂
Power (suc r) = DirProd C₂ (Power r)

positions : (r : ℕ) → Fin (2 ^ suc r) ≃ fst (Power r)
positions zero = idEquiv _
positions (suc r) = compEquiv (invEquiv (factorEquiv {2} {2 ^ suc r}))
  (≃-× (idEquiv _) (positions r))

axis : (r : ℕ) → fst (Power r)
axis zero = fone
axis (suc r) = fzero , axis r

module From {G : Group₀} (c : Comm G) (two : (x : fst G) → Period 2 G x)
  (n : ℕ) (table : Fin (2 ^ suc n) ≃ fst G) (v : fst G)
  (nonzero : ¬ (v ≡ GroupStr.1g (snd G))) where
  private
    N = 2 ^ suc n
    Independent : ℕ → Type₀
    Independent r = Σ[ i ∈ GroupHom (Power r) G ] isInjective i × (fst i (axis r) ≡ v)
    module V = GroupStr (snd G)
    i = Generated.hom G v 1 (two v)
    mono : isInjective i
    mono k = ℤ/2-elim {A = λ b → isInKer i b → b ≡ fzero} (λ _ → refl)
      (λ p → Empty.rec (nonzero (sym (V.·IdR v) ∙ p))) k

    abstract
      adjoin : (r : ℕ) → 2 ^ suc r < N → Independent r → Independent (suc r)
      adjoin r room (f , inj , hit) = compGroupHom swap A.hom , (λ { (b , u) p →
        let q = A.injective (u , b) p in ≡-× (cong snd q) (cong fst q) }) , A.first (axis r) ∙ hit
        where
        module A = Add c two N table (2 ^ suc r) (positions r) room f inj
        swap : GroupHom (Power (suc r)) (DirProd (Power r) C₂)
        swap = (λ { (b , x) → x , b }) , makeIsGroupHom (λ _ _ → refl)

      build : (r : ℕ) → 2 ^ suc r ≤ N → Independent r
      build zero t = i , mono , V.·IdR _
      build (suc r) t = adjoin r room (build r (<-weaken room))
        where
        room : 2 ^ suc r < N
        room = <≤-trans (<-^ˡ {suc r} {suc (suc r)} {0} ≤-refl) t

    basis = build n ≤-refl
  chart : GroupEquiv (Power n) G
  chart = Full.chart N (positions n) (equivalence-bound table (fin-bound N))
    (fst basis) (fst (snd basis))

  abstract
    marked : fst (fst chart) (axis n) ≡ v
    marked = snd (snd basis)

module At {G : Group₀} (c : Comm G) (two : (x : fst G) → Period 2 G x)
  (n : ℕ) (table : Fin (2 ^ suc n) ≃ fst G) where
  private
    module V = GroupStr (snd G)
    first : 1 < 2 ^ suc n
    first = <-^ˡ {0} {suc n} {0} (n , +-suc n 0 ∙ cong suc (+-zero n))
    module Start = Find (EquivPresDiscrete table discreteFin) 1 (2 ^ suc n) first
      (λ _ → V.1g) (fst table)
      (λ {u} {v} p → sym (retEq table u) ∙ cong (invEq table) p ∙ retEq table v)
    v = fst table (fst Start.outside)
  open From c two n table v (λ t → snd Start.outside (fzero , sym t)) public using (chart; marked)
