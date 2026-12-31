{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NormalizedSection where

-- Three cyclic factors with lifts of the prescribed periods in a
-- specified kernel admit an actual section contained in that kernel.

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period)
open import TwoCyclicMarks using (module Cyclic)

private module CyclicProductSection where
  -- Homomorphic lifts from finite products of cyclic groups.
  -- Only the chosen axes need lifts of the prescribed periods.
  open import Cubical.Foundations.Prelude hiding (lift; Lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (_×_; ≡-×)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using
    (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
  open import StemThree.CyclicPower using (module Generated)
  open import CyclicStabilization using (combine)
  open IsGroupHom

  module Along {A B : Group₀} (c : Comm A) (p : GroupHom A B) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)

    Lift : {D : Group₀} → GroupHom D B → Type₀
    Lift {D} f = Σ[ s ∈ GroupHom D A ] ((x : fst D) → fst p (fst s x) ≡ fst f x)

    Lifts : Group₀ → Type₀
    Lifts D = (f : GroupHom D B) → Lift f

    Splitting = Σ[ s ∈ GroupHom B A ] ((x : fst B) → fst p (fst s x) ≡ x)

    Over : {D : Group₀} → GroupHom D B → Type₀
    Over f = T.∥ Lift f ∥₁

    Supports : Group₀ → Type₀
    Supports D = (f : GroupHom D B) → Over f

    Section = T.∥ Splitting ∥₁

    module At (m : ℕ) where
      module C = Cyclic (suc m)
      private
        axis = C.C.generator
        module With (f : GroupHom C.group B) (a : fst A)
          (t : Period (suc (suc m)) A a) (e : fst p a ≡ fst f axis) where
          module D = Generated A a (suc m) t
          abstract
            lift : Lift f
            lift = D.hom , C.agree (compGroupHom D.hom p) f
              (cong (fst p) (X.·IdR a) ∙ e)

      abstract
        chosen : ((y : fst B) → Σ[ x ∈ fst A ] Period (suc (suc m)) A x × (fst p x ≡ y)) →
          Lifts C.group
        chosen hits f = let x , t , e = hits (fst f axis) in With.lift f x t e

        cyclic : ((y : fst B) → T.∥ Σ[ x ∈ fst A ] Period (suc (suc m)) A x × (fst p x ≡ y) ∥₁) →
          Supports C.group
        cyclic hits f = T.map (λ { (x , t , e) → With.lift f x t e }) (hits (fst f axis))

    module Factors (D E : Group₀) where
      private
        module U = GroupStr (snd D)
        module V = GroupStr (snd E)
        l : GroupHom D (DirProd D E)
        l = (λ x → x , V.1g) , makeIsGroupHom λ _ _ → ≡-× refl (sym (V.·IdR _))
        r : GroupHom E (DirProd D E)
        r = (λ y → U.1g , y) , makeIsGroupHom λ _ _ → ≡-× (sym (U.·IdR _)) refl

        abstract
          pair : (f : GroupHom (DirProd D E) B) → Lift (compGroupHom l f) →
            Lift (compGroupHom r f) → Lift f
          pair f (s , d) (t , e) = combine c s t ,
            λ { (x , y) → pres· (snd p) (fst s x) (fst t y)
              ∙ cong₂ Y._·_ (d x) (e y) ∙ sym (pres· (snd f) (fst l x) (fst r y))
              ∙ cong (fst f) (≡-× (U.·IdR x) (V.·IdL y)) }

      abstract
        chosen : Lifts D → Lifts E → Lifts (DirProd D E)
        chosen a b f = pair f (a (compGroupHom l f)) (b (compGroupHom r f))

        product : Supports D → Supports E → Supports (DirProd D E)
        product a b f = T.map2 (pair f) (a (compGroupHom l f)) (b (compGroupHom r f))

    private
      abstract
        close : {D : Group₀} (e : GroupEquiv D B) → Lift (GroupEquiv→GroupHom e) → Splitting
        close e (s , q) = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) s ,
          λ y → q (invEq (fst e) y) ∙ secEq (fst e) y

    abstract
      chosen-section : {D : Group₀} → GroupEquiv D B → Lifts D → Splitting
      chosen-section e lifts = close e (lifts (GroupEquiv→GroupHom e))

      section : {D : Group₀} → GroupEquiv D B → Supports D → Section
      section e lifts = T.map (close e) (lifts (GroupEquiv→GroupHom e))

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)

module Along {A B X : Group₀} (c : Comm A) (p : GroupHom A B) (q : GroupHom A X)
  (m : ℕ) where
  private
    n = suc (suc m)
    C = Cyclic.group (suc m)
    K = DirProd C C
    R = kerGroup q
    inclusion : GroupHom R A
    inclusion = fst , makeIsGroupHom λ _ _ → refl
    comm : Comm R
    comm x y = kerGroup≡ q (c (fst x) (fst y))
    module S = CyclicProductSection.Along comm (compGroupHom inclusion p)

  module With (e : GroupEquiv (DirProd C K) B)
    (hits : (y : fst B) → Σ[ x ∈ fst A ] (fst p x ≡ y) × isInKer q x)
    (order : (y : fst B) → Period n A (fst (hits y))) where
    private
      abstract
        axis : (y : fst B) → Σ[ x ∈ fst R ] Period n R x × (fst p (fst x) ≡ y)
        axis y = x , kerGroup≡ q (homPresℤ· inclusion x (pos n) ∙ order y) , fst (snd (hits y))
          where
          x : fst R
          x = fst (hits y) , snd (snd (hits y))
      one = S.At.chosen m axis
      pair = S.Factors.chosen C C one one
      split = S.chosen-section e (S.Factors.chosen C K one pair)

    section : GroupHom B A
    section = compGroupHom (fst split) inclusion

    abstract
      read : (u : fst B) → fst p (fst section u) ≡ u
      read = snd split

      zero : (u : fst B) → isInKer q (fst section u)
      zero u = snd (fst (fst split) u)
