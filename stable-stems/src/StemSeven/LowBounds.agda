{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowBounds where

-- The primary decomposition of π₁₀ S³ reduces the upper bound on
-- its image to a test on 4-torsion and a bound on 9-torsion.
-- The exponent-two kernel is what lets the test propagate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound; pair-label; pair-label-injective)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CoprimeSplit using (product)
import StemSeven.CoprimeSplit as CRT
import StemSeven.TorsionTransfer as TT

private
  open IsGroupHom
  times : ℕ → ℕ
  times 0 = 4
  times (suc n) = times n · 2

  pair : {A B : Type₀} {m n : ℕ} → Bound m A → Bound n B → Bound (m · n) (A × B)
  pair a b l f = T.rec2 T.squash₁ (λ { (u , e) (v , r) →
    T.∣ (λ i → pair-label (u i , v i)) ,
      (λ i j p → ≡-× (e i j (cong fst (pair-label-injective p)))
        (r i j (cong snd (pair-label-injective p)))) ∣₁ }) (a l (fst ∘ f)) (b l (snd ∘ f))

module On (S : Group₀) (comm : TT.Comm S)
  (period : (x : fst S) → pos 46080 ℤ[ S ]· x ≡ GroupStr.1g (snd S))
  (five : GroupEquiv (ℤGroup/ 5) (TT.Torsion.group S comm 5)) where
  module L = TT.Torsion S comm
  private
    module H = GroupStr (snd S)
    module D = CRT.On S comm
    module P = D.Split 5 9216 (TT.inverse 5 9216 1 1843 refl)
    module Q = D.Split 9 1024 (TT.inverse 9 1024 4 455 refl)

  split : GroupEquiv (DirProd (L.group 5) (DirProd (L.group 9) (L.group 1024))) S
  split = compGroupEquiv (product idGroupEquiv Q.equivalence)
    (compGroupEquiv P.equivalence (D.full 46080 period))

  AtThree = Bound 3 (fst (L.group 9))

  module Image {G : Group₀} (E : GroupHom S G) where
    private
      module V = GroupStr (snd G)

    Kills : ℕ → Type₀
    Kills n = (x : fst S) → pos n ℤ[ S ]· x ≡ H.1g → isInKer E x

    Kernel = (x : fst S) → isInKer E x → pos 2 ℤ[ S ]· x ≡ H.1g

    private
      Pair = fst (L.group 5) × fst (L.group 9)
      read : Pair → fst G
      read (a , b) = fst E (fst a H.· fst b)

      selected : Kills 1024 → (u : fst (L.group 5)) → (v : fst (L.group 9)) →
        (w : fst (L.group 1024)) → read (u , v) ≡ fst E (fst (fst split) (u , v , w))
      selected kill (x , _) (y , _) (z , p) = pres· (snd E) x y
        ∙ cong (fst E x V.·_) (sym (V.·IdR _) ∙ cong (fst E y V.·_) (sym (kill z p))
          ∙ sym (pres· (snd E) y z)) ∙ sym (pres· (snd E) x (y H.· z))

      grow : Kernel → Kills 4 → (n : ℕ) → Kills (times n)
      grow ker kill 0 = kill
      grow ker kill (suc n) x p = kill x (multiply S x 2 2
        ∙ ker (pos 2 ℤ[ S ]· x) (grow ker kill n _ (sym (multiply S x (times n) 2) ∙ p)))

    abstract
      all : Kills 1024 → AtThree → ImageBound 15 (fst E)
      all kill three = image-via (fst E) read choose
        (source-bound read (pair (group-equiv-bound five (fin-bound 5)) three))
        where
        choose : (x : fst S) → T.∥ Σ[ p ∈ Pair ] read p ≡ fst E x ∥₁
        choose x = T.∣ (fst u , fst (snd u)) , selected kill (fst u) (fst (snd u)) (snd (snd u))
          ∙ cong (fst E) (secEq (fst split) x) ∣₁
          where
          u : fst (DirProd (L.group 5) (DirProd (L.group 9) (L.group 1024)))
          u = invEq (fst split) x

      from-four : Kernel → Kills 4 → AtThree → ImageBound 15 (fst E)
      from-four ker kill = all (grow ker kill 8)

  abstract
    small : isContr (fst (L.group 2)) → AtThree → Bound 15 (fst S)
    small h = Image.from-four idGroupHom
      (λ x p → cong (pos 2 ℤ[ S ]·_) p ∙ rUnitℤ· S (pos 2))
      (λ x p → trivial x (trivial _ (sym (multiply S x 2 2) ∙ p)))
      where
      trivial : (x : fst S) → pos 2 ℤ[ S ]· x ≡ H.1g → x ≡ H.1g
      trivial x p = cong fst (isContr→isProp h (x , p) (GroupStr.1g (snd (L.group 2))))
