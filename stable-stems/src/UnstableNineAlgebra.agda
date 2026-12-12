{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableNineAlgebra where

-- Algebra for π₉(S³). Given A ≃ ℤ/24 × U and the two exact sequences
-- in solve, we prove U ≃ ℤ/3 without choosing a splitting of A → F.
--
-- First label the image of C by residues modulo 12. This bounds A
-- by 72 and gives a zero test on U. Find an element of U surviving
-- doubling, then use its first three powers to exhaust the bound.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat using (ℕ; suc; _·_; _≡ᵇ_; ≡ᵇ→≡; ·-comm; snotz)
open import Cubical.Data.Nat.Order using (≤-antisym; ≤-·-cancelˡ; ≤-reflexive)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Nat.Mod using (_mod_; mod<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (discreteFin; Iso-Fin×Fin-Fin·; isSetFin)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (Dec; yes; no; isPropDec; ¬_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

open import StemSeven.Residues using (each; reduce)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import StemSeven.JamesCyclicImage as Transfer
import StemSeven.Cyclic240 as Cyclic
import StemSeven.Divisibility as D
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound; surjection-bound)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.BoundExhaustion using (exhausts)
open import StemThree.TwoPrimaryReadout using (multiply)

-- The quotient of ℤ/24 by its two-torsion

private
  check : ℕ → Bool
  check x = ((2 · x) mod 24) ≡ᵇ (2 · (x mod 12))

  abstract
    calculation : (i : Fin 24) → ((2 · fst i) mod 24) ≡ 2 · (fst i mod 12)
    calculation i = ≡ᵇ→≡ (each 24 check tt i)

    cancel : (i j : ℕ) → 2 · i ≡ 2 · j → i ≡ j
    cancel i j p = ≤-antisym (≤-·-cancelˡ {k = 1} (≤-reflexive p))
      (≤-·-cancelˡ {k = 1} (≤-reflexive (sym p)))

  module Quotient (C : Group₀) (e : GroupEquiv (ℤGroup/ 24) C) where
    p = GroupEquiv→GroupHom (invGroupEquiv e)
    module V = GroupStr (snd C)

    abstract
      detect : (x y : fst C) → fst p x ≡ fst p y → x ≡ y
      detect x y a = sym (secEq (fst e) x) ∙ cong (fst (fst e)) a ∙ secEq (fst e) y

      comm : Comm C
      comm x y = detect _ _ (IsGroupHom.pres· (snd p) x y
        ∙ +ₘ-comm {n = 23} (fst p x) (fst p y) ∙ sym (IsGroupHom.pres· (snd p) y x))

    double = Torsion.scale C comm 2

    label : fst C → Fin 12
    label x = fst (fst p x) mod 12 , <→<ᵗ (mod< 11 _)

    abstract
      number : (x : fst C) → fst (fst p (fst double x)) ≡ 2 · fst (label x)
      number x = cong fst (homPresℤ· p x (pos 2)) ∙ reduce 23 (fst p x) 2 ∙ calculation (fst p x)

      forward : (x y : fst C) → label x ≡ label y → fst double x ≡ fst double y
      forward x y a = detect _ _ (toℕ-injective {k = 24}
        (number x ∙ cong (λ z → 2 · fst z) a ∙ sym (number y)))

      backward : (x y : fst C) → fst double x ≡ fst double y → label x ≡ label y
      backward x y a = toℕ-injective {k = 12} (cancel _ _
        (sym (number x) ∙ cong (λ z → fst (fst p z)) a ∙ number y))


private
  abstract
    cyclic : (C F : Group₀) (c : GroupHom C F) (e : GroupEquiv (ℤGroup/ 24) C) →
      ((x : fst C) → isInKer c x → pos 2 ℤ[ C ]· x ≡ GroupStr.1g (snd C)) →
      ((x : fst C) → pos 2 ℤ[ C ]· x ≡ GroupStr.1g (snd C) → isInKer c x) →
      Σ[ label ∈ (fst C → Fin 12) ] ((x y : fst C) → ((label x ≡ label y) ≃ (fst c x ≡ fst c y)))
    cyclic C F c e f g = label , λ x y → propBiimpl→Equiv
      (isSetFin {k = 12} _ _) (GroupStr.is-set (snd F) _ _)
      (λ p → Transfer.Argument.transfer double c g x y (forward x y p))
      (λ p → backward x y (Transfer.Argument.transfer c double f x y p))
      where open Quotient C e

-- Exactness gives decidable zero and a bound on the size of A.

private
  ZeroTest : (G : Group₀) → Type₀
  ZeroTest G = (x : fst G) → Dec (x ≡ GroupStr.1g (snd G))

private
  abstract
    detect : {G H : Group₀} (f : GroupHom G H) → isInjective f → ZeroTest H → ZeroTest G
    detect f inj dec x with dec (fst f x)
    ... | yes p = yes (inj x p)
    ... | no p = no λ q → p (cong (fst f) q ∙ IsGroupHom.pres1 (snd f))

    decide : {K G H : Group₀} (i : GroupHom K G) (f : GroupHom G H)
      (lift' : (x : fst G) → isInKer f x → isInIm i x)
      (inside : (u : fst K) → Dec (isInKer i u)) → ZeroTest H → ZeroTest G
    decide {G = G} i f lift' inside test x with test (fst f x)
    ... | no p = no λ q → p (cong (fst f) q ∙ IsGroupHom.pres1 (snd f))
    ... | yes p = PT.rec (isPropDec (GroupStr.is-set (snd G) _ _))
      (λ { (u , q) → subst (λ y → Dec (y ≡ GroupStr.1g (snd G))) q (inside u) }) (lift' x p)

    equiv-test : {G : Group₀} {m : ℕ} (e : GroupEquiv (ℤGroup/ suc m) G) → ZeroTest G
    equiv-test {G} {m} e x with discreteFin {suc m} (invEq (fst e) x) (invEq (fst e) (GroupStr.1g (snd G)))
    ... | yes p = yes (sym (secEq (fst e) x) ∙ cong (fst (fst e)) p ∙ secEq (fst e) _)
    ... | no p = no (p ∘ cong (invEq (fst e)))

private
  module Size (U A F C T : Group₀)
      (q : GroupEquiv (DirProd (ℤGroup/ 24) U) A)
      (a : GroupHom (ℤGroup/ 3) A) (b : GroupHom A F)
      (c : GroupHom C F) (d : GroupHom F T)
      (t : GroupEquiv (ℤGroup/ 2) T)
      (ai : isInjective a)
      (ba : (x : fst A) → isInKer b x → isInIm a x)
      (dc : (x : fst F) → isInKer d x → isInIm c x)
      (label : fst C → Fin 12)
      (same : (x y : fst C) → (label x ≡ label y) ≃ (fst c x ≡ fst c y)) where
    private
      module C = GroupStr (snd C)
      include : GroupHom U A
      include = compGroupHom {G = DirProd (ℤGroup/ 24) U}
        ((λ x → (0 , tt) , x) , makeIsGroupHom (λ _ _ → refl)) (GroupEquiv→GroupHom q)

      abstract
        c-test : (x : fst C) → Dec (isInKer c x)
        c-test x with discreteFin {12} (label x) (label C.1g)
        ... | yes p = yes (fst (same x C.1g) p ∙ IsGroupHom.pres1 (snd c))
        ... | no p = no λ h → p (invEq (same x C.1g) (h ∙ sym (IsGroupHom.pres1 (snd c))))

        a-test : (u : Fin 3) → Dec (isInKer a u)
        a-test u with discreteFin {3} u (0 , tt)
        ... | yes p = yes (cong (fst a) p ∙ IsGroupHom.pres1 (snd a))
        ... | no p = no (p ∘ ai u)

        im-c : ImageBound 12 (fst c)
        im-c n f = PT.∣ label ∘ f , (λ i j → fst (same (f i) (f j))) ∣₁

        bound-f : Bound 24 (fst F)
        bound-f = extension-from-lift idGroupHom d {m = 2} {n = 12}
          (fst c) (λ l f → group-equiv-bound t (fin-bound 2) l (fst d ∘ f)) dc im-c

        bound-a : Bound 72 (fst A)
        bound-a = extension-from-lift idGroupHom b {m = 24} {n = 3}
          (fst a) (λ l f → bound-f l (fst b ∘ f)) ba (source-bound (fst a) (fin-bound 3))

        inc-mono : isInjective include
        inc-mono x p = cong snd (sym (retEq (fst q) ((0 , tt) , x))
          ∙ cong (invEq (fst q)) (p ∙ sym (IsGroupHom.pres1 (snd q)))
          ∙ retEq (fst q) _)

    abstract
      test : ZeroTest U
      test = detect include inc-mono (decide a b ba a-test (decide c d dc c-test (equiv-test t)))

      bound : Bound 72 (Fin 24 × fst U)
      bound = group-equiv-bound (invGroupEquiv q) bound-a

-- Detect an element surviving doubling. If a(1) lies in the cyclic
-- summand, the projection to U is constant on every fibre of A → F.

private
  Z = ℤGroup/ 24
  one : Fin 24
  one = 1 , tt
  u : Fin 3
  u = 1 , tt

  abstract
    commute : (x y : Fin 24) → pos (fst x) ℤ[ Z ]· y ≡ pos (fst y) ℤ[ Z ]· x
    commute x y = toℕ-injective {k = 24} (reduce 23 y (fst x) ∙ cong (_mod 24) (·-comm (fst x) (fst y))
      ∙ sym (reduce 23 x (fst y)))

    -- If l(y) = 2 r(1) and l(x) = 0, scalar commutation gives
    -- r(2x) = 0 and hence 4x = 0. Together with 3x = 0 this gives x = 0.
    force : (F : Group₀) (l r : GroupHom Z F)
      (kernel : (v : Fin 24) → isInKer r v → pos 2 ℤ[ Z ]· v ≡ (0 , tt))
      (x y : Fin 24) → pos 3 ℤ[ Z ]· x ≡ (0 , tt) → isInKer l x →
      fst l y ≡ pos 2 ℤ[ F ]· fst r one → x ≡ (0 , tt)
    force F l r kernel x y three null p =
      sym (cong (GroupStr._·_ (snd Z) x) three ∙ GroupStr.·IdR (snd Z) x)
        ∙ multiply Z x 2 2 ∙ kernel (pos 2 ℤ[ Z ]· x) vanish
      where
      vanish : isInKer r (pos 2 ℤ[ Z ]· x)
      vanish = cong (fst r) (commute (2 , tt) x)
        ∙ homPresℤ· r (2 , tt) (pos (fst x))
        ∙ cong (pos (fst x) ℤ[ F ]·_) (homPresℤ· r one (pos 2) ∙ sym p)
        ∙ sym (homPresℤ· l y (pos (fst x)))
        ∙ cong (fst l) (commute x y)
        ∙ homPresℤ· l x (pos (fst y))
        ∙ cong (pos (fst y) ℤ[ F ]·_) null ∙ rUnitℤ· F (pos (fst y))

    descent : {A U F : Group₀} (b : GroupHom A F) (π : GroupHom A U)
      (kernel : (x : fst A) → isInKer b x → isInKer π x)
      (x y : fst A) → fst b x ≡ fst b y → fst π x ≡ fst π y
    descent {A} {U} {F} b π kernel x y h =
      GroupTheory.·CancelR U (U.inv (fst π y))
        (cong (fst π x U.·_) (sym (IsGroupHom.presinv (snd π) y))
          ∙ sym (IsGroupHom.pres· (snd π) x (A.inv y))
          ∙ kernel (x A.· A.inv y)
            (IsGroupHom.pres· (snd b) x (A.inv y)
              ∙ cong₂ F._·_ h (IsGroupHom.presinv (snd b) y)
              ∙ F.·InvR (fst b y))
          ∙ sym (U.·InvR (fst π y)))
      where
      module A = GroupStr (snd A)
      module U = GroupStr (snd U)
      module F = GroupStr (snd F)

private
  module Find (U A F C : Group₀)
      (q : GroupEquiv (DirProd Z U) A) (a : GroupHom (ℤGroup/ 3) A)
      (b : GroupHom A F) (c : GroupHom C F) (e : GroupEquiv Z C)
      (ai : isInjective a) (bs : isSurjective b)
      (ba : (x : fst A) → isInKer b x → isInIm a x)
      (ab : (x : fst A) → isInIm a x → isInKer b x)
      (c2 : (x : fst C) → isInKer c x → pos 2 ℤ[ C ]· x ≡ GroupStr.1g (snd C)) where
    private
      module A = GroupStr (snd A)
      module U = GroupStr (snd U)

      back = GroupEquiv→GroupHom (invGroupEquiv q)
      π : GroupHom A U
      π = compGroupHom back (snd , makeIsGroupHom λ _ _ → refl)
      ρ : GroupHom A Z
      ρ = compGroupHom back (fst , makeIsGroupHom λ _ _ → refl)
      inc : GroupHom Z A
      inc = compGroupHom {G = DirProd Z U}
        ((λ x → x , U.1g) , makeIsGroupHom λ x y i → GroupStr._·_ (snd Z) x y , U.·IdR U.1g (~ i))
        (GroupEquiv→GroupHom q)
      l = compGroupHom inc b
      r = compGroupHom (GroupEquiv→GroupHom e) c
      h = compGroupHom a π
      w = compGroupHom a ρ
      z = fst h u

      abstract
        kernel : (x : Fin 24) → isInKer r x → pos 2 ℤ[ Z ]· x ≡ (0 , tt)
        kernel x p = sym (retEq (fst e) _)
          ∙ cong (invEq (fst e)) (homPresℤ· (GroupEquiv→GroupHom e) x (pos 2)
            ∙ c2 _ p ∙ sym (IsGroupHom.pres1 (snd e)))
          ∙ retEq (fst e) _

        triple : {G : Group₀} (v : GroupHom (ℤGroup/ 3) G) →
          pos 3 ℤ[ G ]· fst v u ≡ GroupStr.1g (snd G)
        triple v = sym (homPresℤ· v u (pos 3)) ∙ IsGroupHom.pres1 (snd v)

        from-cyclic : (x : fst A) → isInKer π x → fst inc (fst ρ x) ≡ x
        from-cyclic x p = cong (fst (fst q)) (λ i → fst ρ x , p (~ i)) ∙ secEq (fst q) x

        first : ¬ (z ≡ U.1g) → ¬ (pos 2 ℤ[ U ]· z ≡ U.1g)
        first nz p = nz (sym (cong (z U.·_) p ∙ U.·IdR z) ∙ triple h)

      module Descend (p : z ≡ U.1g) where
        V = fiber (fst b) (fst r one)

        abstract
          trivial : (i : Fin 3) → isInKer h i
          trivial (0 , _) = IsGroupHom.pres1 (snd h)
          trivial (1 , _) = p
          trivial (2 , _) = IsGroupHom.pres· (snd h) u u ∙ cong₂ U._·_ p p ∙ U.·IdR _
          trivial (suc (suc (suc i)) , ())

          vanishes : (x : fst A) → isInKer b x → isInKer π x
          vanishes x e = PT.rec (U.is-set _ _)
            (λ { (v , q) → cong (fst π) (sym q) ∙ trivial v }) (ba x e)

          constant : (v v′ : V) → fst π (fst v) ≡ fst π (fst v′)
          constant (x , q) (y , q′) = descent b π vanishes x y (q ∙ sym q′)

          nonzero : (v : V) → ¬ (pos 2 ℤ[ U ]· fst π (fst v) ≡ U.1g)
          nonzero (x , eq) zz = snotz (cong fst (ai u
            (sym (from-cyclic (fst a u) p) ∙ cong (fst inc) id ∙ IsGroupHom.pres1 (snd inc))))
            where
            y : fst A
            y = pos 2 ℤ[ A ]· x
            id : fst w u ≡ (0 , tt)
            id = force F l r kernel (fst w u) (fst ρ y) (triple w)
              (cong (fst b) (from-cyclic (fst a u) p) ∙ ab (fst a u) PT.∣ u , refl ∣₁)
              (cong (fst b) (from-cyclic y (homPresℤ· π x (pos 2) ∙ zz))
                ∙ homPresℤ· b x (pos 2) ∙ cong (pos 2 ℤ[ F ]·_) eq)

        read : PT.∥ V ∥₁ → fst U
        read = PT.rec→Set U.is-set (fst π ∘ fst) constant

        abstract
          second : (v : PT.∥ V ∥₁) → ¬ (pos 2 ℤ[ U ]· read v ≡ U.1g)
          second v eq = PT.rec isProp⊥ (λ w → nonzero w
            (cong (pos 2 ℤ[ U ]·_ ∘ read) (PT.squash₁ PT.∣ w ∣₁ v) ∙ eq)) v

    abstract
      element : ZeroTest U → Σ[ x ∈ fst U ] ¬ (pos 2 ℤ[ U ]· x ≡ U.1g)
      element test with test z
      ... | no nz = z , first nz
      ... | yes p = Descend.read p v , Descend.second p v
        where
        v : PT.∥ Descend.V p ∥₁
        v = bs (fst r one)

-- The 24 × 3 distinct pairs exhaust the bound on A.

private
  module Saturate (U : Group₀) (bound : Bound 72 (Fin 24 × fst U))
      (x : fst U) (twice : ¬ (pos 2 ℤ[ U ]· x ≡ GroupStr.1g (snd U))) where
    private
      module U = GroupStr (snd U)
      module E = D.On U x
      module P = Cyclic.Distinct U x 2

      chart : Iso (Fin 24 × Fin 3) (Fin 72)
      chart = Iso-Fin×Fin-Fin·

      enumerate : Fin 72 → Fin 24 × fst U
      enumerate z = fst (Iso.inv chart z) , P.powers (snd (Iso.inv chart z))

      abstract
        apart : E.Apart 2
        apart (0 , _) p = twice (cong (pos 2 ℤ[ U ]·_) (sym (U.·IdR x) ∙ p) ∙ rUnitℤ· U (pos 2))
        apart (1 , _) p = twice p
        apart (suc (suc i) , ())

        inj : {i j : Fin 3} → P.powers i ≡ P.powers j → i ≡ j
        inj {i} {j} p = toℕ-injective {k = 3} (E.distinct 2 apart i j p)

        full : {i j : Fin 72} → enumerate i ≡ enumerate j → i ≡ j
        full {i} {j} p = sym (Iso.sec chart i)
          ∙ cong (Iso.fun chart) (≡-× (cong fst p)
            (inj {snd (Iso.inv chart i)} {snd (Iso.inv chart j)} (cong snd p)))
          ∙ Iso.sec chart j

        bound-u : Bound 3 (fst U)
        bound-u = surjection-bound P.powers (λ y → PT.map
          (λ { (i , p) → snd (Iso.inv chart i) , cong snd p })
          (exhausts {m = 72} bound enumerate full ((0 , tt) , y))) (fin-bound 3)

    abstract
      equivalence : GroupEquiv (ℤGroup/ 3) U
      equivalence = P.From.equivalence bound-u inj

-- The exact sequences determine the remaining summand U.

abstract
  solve : (U A F C T : Group₀)
    (q : GroupEquiv (DirProd (ℤGroup/ 24) U) A)
    (a : GroupHom (ℤGroup/ 3) A) (b : GroupHom A F)
    (c : GroupHom C F) (d : GroupHom F T)
    (e : GroupEquiv (ℤGroup/ 24) C) (t : GroupEquiv (ℤGroup/ 2) T)
    (ai : isInjective a) (bs : isSurjective b)
    (ba : (x : fst A) → isInKer b x → isInIm a x)
    (ab : (x : fst A) → isInIm a x → isInKer b x)
    (dc : (x : fst F) → isInKer d x → isInIm c x)
    (c2 : (x : fst C) → isInKer c x → pos 2 ℤ[ C ]· x ≡ GroupStr.1g (snd C))
    (twoc : (x : fst C) → pos 2 ℤ[ C ]· x ≡ GroupStr.1g (snd C) → isInKer c x) →
    GroupEquiv (ℤGroup/ 3) U
  solve U A F C T q a b c d e t ai bs ba ab dc c2 twoc =
    let x , p = Find.element U A F C q a b c e ai bs ba ab c2 S.test
    in Saturate.equivalence U S.bound x p
    where
    module S = Size U A F C T q a b c d t ai ba dc
      (fst (cyclic C F c e c2 twoc)) (snd (cyclic C F c e c2 twoc))
