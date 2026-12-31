{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimLocalizedAxes where

-- Passing from the product model to the fibre in degree 21 needs
-- one weaker statement than a full comparison of groups. It suffices
-- to divide the boundary by three inside the preceding kernel.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SaturatedKernel using (DividesKernel)

private module ReducedKernelDivision where
  -- A map from a p-divisible group to a group without elements
  -- of order p² has p-divisible kernel. The second division shows
  -- that the first root is still in the kernel.
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import RelativeMultiple using (Divisible)
  open import PrimeTransfer using (Reduced)

  abstract
    divide : {A B : Group₀} (p : ℕ) (f : GroupHom A B) →
      Divisible p A → Reduced p B → DividesKernel p f
    divide {A} {B} p f source target x e = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (w , u) → let b = sym (homPresℤ· f w (pos p)) ∙ cong (fst f) u in
        v , t , sym b ∙ target (fst f w) (cong (pos p ℤ[ B ]·_) b
          ∙ sym (homPresℤ· f v (pos p)) ∙ cong (fst f) t ∙ e) }) (source v) }) (source x)

open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Killed; Divisible)
open import PrimeTransfer using (Reduced; module Along)
open import MultipleLift using (Divides; module By)
open import RimProductRealization using (Model; Comparison)
open import RimProductAxes using (U; V; E; split; α; β)
open import FibreCohomology using (fibre; down)
import MultipleDetection

open IsGroupHom

D = π'Gr 19 Model

module Given {F : Pointed₀} (c : isConnected 8 (typ F)) (j : Model →∙ F)
  (cj : isConnectedFun 4 (fst j)) (test : Comparison j) where
  module Q = π'LES j
  G = π'Gr 20 F
  map = Q.A→B 20
  first = compGroupHom α map
  second = compGroupHom β map

  private
    module R = MultipleDetection.By.On 3 Q.fib (cj (pt F))
    module Small = GroupStr (snd D)
    module X = GroupStr (snd G)
    module Y = GroupStr (snd (π'Gr 19 Q.fib))
    d = Q.B→fib 19
    r = Q.fib→A 19
    module Compare = By.Exact 3 (Q.fib→A 20) map d
      (Q.Ker-A→B⊂Im-fib→A 20) (Q.Im-fib→A⊂Ker-A→B 20)
      (Q.Ker-B→fib⊂Im-A→B 19) (Q.Im-A→B⊂Ker-B→fib 19)
      (π'-comm 19 {A = Model})

    module Previous = By.Exact 3 (Q.fib→A 19) (Q.A→B 19) (Q.B→fib 18)
      (Q.Ker-A→B⊂Im-fib→A 19) (Q.Im-fib→A⊂Ker-A→B 19)
      (Q.Ker-B→fib⊂Im-A→B 18) (Q.Im-A→B⊂Ker-B→fib 18)
      (π'-comm 18 {A = Model})

    abstract
      enough : isContr (fst (π'Gr 18 R.L.W))
      enough = R.vanishing 18 (λ A k → fibre (fst j) (isConnectedSubtr 3 5 c) A 21
        (isEquiv→isEmbedding (test A k)) (pt F))

      previous : Divisible 3 (π'Gr 19 Q.fib)
      previous = R.L.At.divide 17 (R.vanishing 17 (λ A k → down A 20
        (fibre (fst j) (isConnectedSubtr 3 5 c) A 21 (isEquiv→isEmbedding (test A k)) (pt F))))

      reduced : Killed 6 D → Reduced 3 D
      reduced small x t = sym (Small.·IdR _) ∙ cong ((pos 3 ℤ[ D ]· x) Small.·_)
        (sym (sym (multiply D x 2 3) ∙ small x)) ∙ t

  abstract
    comparison : Divides 3 map
    comparison = Compare.square (R.L.At.divide 18 enough) (R.L.At.cancel 17 enough)

    reduced-previous : Killed 6 D → Reduced 3 (π'Gr 19 F)
    reduced-previous small = Along.target 3 (π'-comm 18 {A = Model}) (π'-comm 18 {A = F}) (Q.A→B 19)
      (Previous.square previous (R.L.At.cancel 16 (R.vanishing 17 (λ A k → down A 20
        (fibre (fst j) (isConnectedSubtr 3 5 c) A 21 (isEquiv→isEmbedding (test A k)) (pt F))))))
      (reduced small)

    axes : Killed 6 D → isSurjective E → (x : fst G) →
      T.∥ Σ[ u ∈ fst U ] Σ[ v ∈ fst V ] Σ[ y ∈ fst G ]
        (fst first u X.· fst second v) X.· (pos 3 ℤ[ G ]· y) ≡ x ∥₁
    axes small onto x = T.rec T.squash₁ (λ { (z , a , e) → T.rec T.squash₁
      (λ { (y , p) → adjust y (homPresℤ· d y (pos 3)
        ∙ cong (pos 3 ℤ[ π'Gr 19 Q.fib ]·_) p ∙ a) }) (Q.Ker-fib→A⊂Im-B→fib 19 z e) })
      (ReducedKernelDivision.divide 3 r previous (reduced small) (fst d x)
        (Q.Im-B→fib⊂Ker-fib→A 19 _ T.∣ x , refl ∣₁))
      where
      Goal : Type₀
      Goal = T.∥ Σ[ u ∈ fst U ] Σ[ v ∈ fst V ] Σ[ y ∈ fst G ]
        (fst first u X.· fst second v) X.· (pos 3 ℤ[ G ]· y) ≡ x ∥₁
      adjust : (y : fst G) → fst d (pos 3 ℤ[ G ]· y) ≡ fst d x → Goal
      adjust y p = T.rec T.squash₁ (λ { (t , q) → T.map
        (λ { (u , v , b) → u , v , y ,
          cong (X._· (pos 3 ℤ[ G ]· y)) (sym (pres· (snd map) _ _) ∙ cong (fst map) b ∙ q)
          ∙ sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL _) ∙ X.·IdR _ }) (split onto t) })
        (Q.Ker-B→fib⊂Im-A→B 19 (x X.· X.inv (pos 3 ℤ[ G ]· y))
          (pres· (snd d) x _ ∙ cong (fst d x Y.·_) (presinv (snd d) _ ∙ cong Y.inv p) ∙ Y.·InvR _))
