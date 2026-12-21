{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RelativeRoots where

-- Relative lifting modulo m when the comparison fibre admits m-th roots.
-- An auxiliary projection can simultaneously be kept zero when it is
-- onto on the source.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

Two : Group₀ → Type₀
Two G = (x : fst G) → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)

Halves : Group₀ → Type₀
Halves G = (x : fst G) → T.∥ Σ[ v ∈ fst G ] pos 2 ℤ[ G ]· v ≡ x ∥₁

module Along {X Y : Pointed₀} (j : X →∙ Y) (n : ℕ) where
  module G = π'LES j
  i = G.A→B (suc n)
  A = π'Gr (suc n) X
  B = π'Gr (suc n) Y
  private
    d = G.B→fib n
    D = π'Gr n G.fib
    module B = GroupStr (snd B)
    module D = GroupStr (snd D)
    sub : fst B → fst B → fst B
    sub x y = x B.· B.inv y
    abstract
      same : {C : Group₀} (f : GroupHom B C) (x y : fst B) →
        fst f x ≡ fst f y → isInKer f (sub x y)
      same {C} f x y p = pres· (snd f) x (B.inv y)
        ∙ cong₂ (GroupStr._·_ (snd C)) p (presinv (snd f) y) ∙ GroupStr.·InvR (snd C) _

      forget : {C : Group₀} (f : GroupHom B C) (x y : fst B) →
        isInKer f y → fst f (sub x y) ≡ fst f x
      forget {C} f x y p = pres· (snd f) x (B.inv y)
        ∙ cong (GroupStr._·_ (snd C) _) (presinv (snd f) y
          ∙ cong (GroupStr.inv (snd C)) p ∙ GroupTheory.inv1g C)
        ∙ GroupStr.·IdR (snd C) _

  module At (two : Two (π'Gr n X)) (halves : Halves D) (m : ℕ)
    (roots : (x : fst D) → T.∥ Σ[ v ∈ fst D ] pos m ℤ[ D ]· v ≡ x ∥₁)
    {C : Group₀} (f : GroupHom B C) (period : (v : fst B) → isInKer f (pos m ℤ[ B ]· v)) where
    private
      abstract
        correct : (x : fst B) →
          T.∥ Σ[ z ∈ fst B ] pos m ℤ[ D ]· fst d z ≡ fst d x ∥₁
        correct x = T.rec T.squash₁ (λ { (v , p) → T.rec T.squash₁ (λ { (w , q) →
          T.map (λ { (z , r) → z , cong (pos m ℤ[ D ]·_) r ∙ p })
            (G.Ker-fib→A⊂Im-B→fib n v (cong (fst (G.fib→A n)) (sym q)
              ∙ homPresℤ· (G.fib→A n) w (pos 2) ∙ two _)) }) (halves v) }) (roots (fst d x))
        coh : (x z : fst B) → pos m ℤ[ D ]· fst d z ≡ fst d x →
          isInIm i (sub x (pos m ℤ[ B ]· z))
        coh x z p = G.Ker-B→fib⊂Im-A→B n _ (same d x _ (sym p ∙ sym (homPresℤ· d z (pos m))))

    abstract
      lift : (x : fst B) → isInIm (compGroupHom i f) (fst f x)
      lift x = T.rec T.squash₁ (λ { (z , p) → T.map
        (λ { (a , r) → a , cong (fst f) r ∙ forget f x _ (period z) })
        (coh x z p) }) (correct x)

      relative : {P : Group₀} (g : GroupHom B P) → isSurjective (compGroupHom i g)
        → (x : fst B) → isInKer g x →
        T.∥ Σ[ a ∈ fst A ] isInKer (compGroupHom i g) a × (fst f (fst i a) ≡ fst f x) ∥₁
      relative {P} g onto x e = T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁
        (λ { (t , q) → let b = sub z (fst i t) in
          T.map (λ { (a , r) → a , (cong (fst g) r ∙ forget g x _
            (homPresℤ· g b (pos m) ∙ cong (pos m ℤ[ P ]·_) (same g z _ (sym q))
              ∙ rUnitℤ· P (pos m)) ∙ e) , (cong (fst f) r ∙ forget f x _ (period b)) })
            (coh x b (cong (pos m ℤ[ D ]·_)
              (forget d z _ (G.Im-A→B⊂Ker-B→fib n _ T.∣ t , refl ∣₁)) ∙ p)) })
        (onto (fst g z)) }) (correct x)
