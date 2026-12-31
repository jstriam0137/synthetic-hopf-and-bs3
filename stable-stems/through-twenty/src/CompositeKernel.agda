{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CompositeKernel where

-- Multiplicative bound on a composite kernel. The second kernel
-- need not lift in full. An order-four lift in a tower with two
-- involutory kernels then gives an equivalence with ℤ/4.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.BoundTransfers using (group-extension)
open import Cubical.Algebra.Group.Instances.IntMod using () renaming (ℤGroup/_ to C)
import CyclicDyadic
import DyadicCyclicChart

module Along {G H L : Group₀} (f : GroupHom G H) (g : GroupHom H L) where
  h = compGroupHom f g
  K = kerGroup h
  private
    j : GroupHom K H
    fst j z = fst f (fst z)
    snd j = makeIsGroupHom λ x y → IsGroupHom.pres· (snd f) (fst x) (fst y)

  abstract
    bound : {m n : ℕ} → Bound m (Ker f) → Bound n (Ker g) → Bound (n · m) (Ker h)
    bound {m} {n} a b = group-extension j i k
      where
      i : ImageBound n (fst j)
      i l t = T.map (λ { (v , p) → v , λ x y e → cong fst (p x y e) })
        (b l (λ x → fst j (t x) , snd (t x)))
      k : Bound m (Ker j)
      k l t = T.map (λ { (v , p) → v , λ x y e →
        kerGroup≡ j (kerGroup≡ h (cong fst (p x y e))) })
        (a l (λ x → fst (fst (t x)) , snd (t x)))

module Line {G H : Group₀} (f : GroupHom G H) (u : fst G) (p : isInKer f u)
  (cases : (x : fst G) → isInKer f x →
    T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u) ∥₁) where
  open import StemThree.BoundTransfers using (two-candidates-bound)
  abstract
    bound : Bound 2 (Ker f)
    bound = two-candidates-bound (GroupStr.1g (snd (kerGroup f))) (u , p) λ x →
      T.map (Sum.map (kerGroup≡ f) (kerGroup≡ f)) (cases (fst x) (snd x))

module Four {G H L : Group₀} (f : GroupHom G H) (g : GroupHom H L)
  (a : Bound 2 (Ker f)) (b : Bound 2 (Ker g)) (u : fst G)
  (t : pos 2 ℤ[ G ]· u ≡ GroupStr.1g (snd G)) (nz : ¬ (u ≡ GroupStr.1g (snd G))) where
  open Along f g
  module With (x : fst G) (p : isInKer h x) (q : pos 2 ℤ[ G ]· x ≡ u) where
    private
      d = sym (CyclicDyadic.Powers.read G 1 x) ∙ q
      module R = DyadicCyclicChart.Along.Given 1 2 refl {K} (bound a b) (x , p)
        (kerGroup≡ h (cong (λ y → GroupStr._·_ (snd G) y y) d ∙ sym (CyclicDyadic.Powers.read G 1 u) ∙ t))
        (λ r → nz (sym d ∙ cong fst r))
    abstract
      chart : GroupEquiv (C 4) K
      chart = R.chart

      first : fst (fst (fst chart) fone) ≡ x
      first = cong fst R.first
