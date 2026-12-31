{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryLevelStep where

-- Work at a fixed torsion level. A detected family of involutions
-- translates distinct image classes without changing their fourth
-- multiples. At equality this pulls an order-eight test back.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_; +-comm)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import ThreeByThree using (send; Period)
open import DyadicScale using (doubles)
open import BinarySaturation using (Size; Part)
open import BinaryInvolutions using (Large; family; module Along)
open import FiniteKernelLift using (Family)
open import KernelLabels using (restricted; widen)
import FibreSelection
open IsGroupHom

Labels : {H D : Group₀} (h : GroupHom H D) (l : ℕ) → Type₀
Labels {H} h l = Σ[ v ∈ (Fin l → fst H) ]
  ((i : Fin l) → Period 2 H (v i)) × ((i j : Fin l) → fst h (v i) ≡ fst h (v j) → i ≡ j)

unit : (H : Group₀) → Labels (trivGroupHom {G = H} {H = H}) 1
unit H = (λ _ → GroupStr.1g (snd H)) , (λ _ → rUnitℤ· H (pos 2)) ,
  λ { (zero , _) (zero , _) _ → refl }

module At {G H D : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
  (h : GroupHom H D) (vanish : (x : fst G) → isInKer h (fst f x))
  (n m l : ℕ) (s : Labels h l) where
  module A = Along {G} c
  module B = Along {H} d
  module U = GroupStr (snd H)
  module V = GroupStr (snd D)
  module I = Iso (Iso-Fin×Fin-Fin· {m} {l})

  module Given (b : ℕ) (e : Fin b ≃ Part H) (r : ℕ)
    (bound : Bound n (Ker (restricted c f (suc r))))
    (a : Family (n · m) (fst (A.A.group (suc r)))) where
    private module S = B.AtSize b e
    module L = A.A (suc r)
    private module R = B.A (suc r)
    private
      E : fst L.group → fst R.group
      E x = fst f (fst x) , send {n = 2 ^ suc r} f _ (snd x)
      choice = FibreSelection.At.choose (restricted c f (suc r)) n m bound a
        (λ i j → Cubical.Relation.Nullary.mapDec (cong fst) (λ t q → t (kerGroup≡ R.scale q))
          (S.dec (suc r) (E (fst a i)) (E (fst a j))))
    pre : Fin m → fst L.group
    pre i = fst a (fst choice i)
    private
      row : Fin m → Fin l → fst R.group
      row i j = GroupStr._·_ (snd R.group) (E (pre i))
        (fst s j , widen H 1 (suc r) (r , +-comm r 1) _ (fst (snd s) j))

      read : (i : Fin m) (j : Fin l) → fst h (fst (row i j)) ≡ fst h (fst s j)
      read i j = pres· (snd h) _ _ ∙ cong (V._· fst h (fst s j)) (vanish _) ∙ V.·IdL _

      sep : (i u : Fin m) (j w : Fin l) → row i j ≡ row u w → Path (Fin m × Fin l) (i , j) (u , w)
      sep i u j w p = ≡-× (snd choice i u (GroupTheory.·CancelR H (fst s w)
        (cong (λ k → fst (row i k)) (sym z) ∙ cong fst p))) z
        where
        z : j ≡ w
        z = snd (snd s) j w (sym (read i j) ∙ cong (λ x → fst h (fst x)) p ∙ read u w)

    rows : Family (m · l) (fst R.group)
    rows = (λ i → row (fst (I.inv i)) (snd (I.inv i))) ,
      λ {i} {j} p → sym (I.sec i) ∙ cong I.fun (sep _ _ _ _ p) ∙ I.sec j

    abstract
      preserves : (k : Fin (m · l)) →
        Period 4 G (fst (pre (fst (I.inv k)))) → Period 4 H (fst (fst rows k))
      preserves k t = pres· (snd (Torsion.scale H d 4)) _ _ ∙ cong₂ U._·_
        (send {n = 4} f _ t) (widen H 1 2 (1 , refl) _ (fst (snd s) (snd (I.inv k))))
          ∙ U.·IdR _

      pull : Bound (m · l) (fst R.group) → (y : fst R.group) → ¬ Period 4 H (fst y) → Large G
      pull small y z = T.map (λ { (k , p) →
        let x = pre (fst (I.inv k)) in
        (fst x , T.∣ suc r , doubles G (suc r) _ ∙ snd x ∣₁) ,
        λ t → z (subst (Period 4 H) (cong fst p) (preserves k t)) })
        (exhausts small (fst rows) (snd rows) y)

  abstract
    involutions : (b : ℕ) → Size b H → Bound n (Ker (restricted c f 1)) →
      A.Involutions (n · m) → B.Involutions (m · l)
    involutions b v u a = T.map2 (λ e x → Given.rows b e 0 u x) v a

    back : Size (m · l) H → Bound n (Ker (restricted c f 3)) →
      Size (n · m) G → A.Exponent → B.Exponent → Large H → Large G
    back b u v x y a = T.rec2 T.squash₁ (λ e z → T.rec T.squash₁
      (λ { (w , t) → Given.pull (m · l) e 2 u z
        (B.AtSize.upper (m · l) e 3) (fst w , y w) t }) a)
      b (family {G} c (n · m) v x)
