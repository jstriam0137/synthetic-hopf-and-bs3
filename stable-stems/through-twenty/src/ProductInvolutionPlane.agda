{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProductInvolutionPlane where

-- An arbitrary pair of distinct nonzero involutions charts the
-- involutions in a product of two even cyclic groups. The larger
-- product chart need only exist up to propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import ThreeByThree using (send; Period)
open import OrderedBinaryBasis using (positions)
open import FiniteBinaryAxes using (module Full)
open import BinaryFlagChart using (Bit; Plane; Two; Outside; module Over)
import CyclicPrimaryLine

module Along {G : Group₀} (c : Comm G) where
  private module A = Torsion G c 2
  module V = GroupStr (snd G)
  module B = GroupStr (snd A.group)

  abstract
    comm : Comm A.group
    comm u v = kerGroup≡ A.scale (c (fst u) (fst v))

    two : Two A.group
    two z = kerGroup≡ A.scale (cong (V._·_ (fst z)) (sym (V.·IdR _)) ∙ snd z)

  module U = Over {A.group} comm two

  module At (m n k l d : ℕ) (p : 2 · suc m ≡ suc k) (q : 2 · suc n ≡ suc l)
    (include : (x : fst A.group) → Period d G (fst x)) where
    private module J = Torsion G c d
    M = DirProd (ℤGroup/ suc k) (ℤGroup/ suc l)
    private
      module L = CyclicPrimaryLine.With {G = ℤGroup/ suc k} 0 m k idGroupEquiv p
      module R = CyclicPrimaryLine.With {G = ℤGroup/ suc l} 0 n l idGroupEquiv q
      h : fst A.group → fst J.group
      h z = fst z , include z
      f : fst Plane → fst M
      f z = fst L.line (fst z) , fst R.line (snd z)

      abstract
        encode : (x : fst M) → Period 2 M x → Σ[ u ∈ fst Plane ] f u ≡ x
        encode (i , j) t = (fst a , fst b) , ≡-× (snd a) (snd b)
          where
          a : Σ[ w ∈ Fin 2 ] fst L.line w ≡ i
          a = L.cover i (cong fst t)
          b : Σ[ w ∈ Fin 2 ] fst R.line w ≡ j
          b = R.cover j (cong snd t)

        read : (e : GroupEquiv M J.group) (z : fst A.group) →
          Σ[ u ∈ fst Plane ] fst (fst e) (f u) ≡ h z
        read e z = fst x , cong (fst (fst e)) (snd x) ∙ secEq (fst e) (h z)
          where
          x : Σ[ u ∈ fst Plane ] f u ≡ invEq (fst e) (h z)
          x = encode (invEq (fst e) (h z))
            (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) (h z)
              (kerGroup≡ J.scale (snd z)))

        bound : GroupEquiv M J.group → Bound 4 (fst A.group)
        bound e r v = T.∣ (λ i → invEq (positions 1) (fst (at i))) ,
          (λ i j t → kerGroup≡ A.scale (cong fst
            (sym (snd (at i)) ∙ cong (λ u → fst (fst e) (f u))
              (sym (secEq (positions 1) (fst (at i))) ∙ cong (fst (positions 1)) t
                ∙ secEq (positions 1) (fst (at j))) ∙ snd (at j)))) ∣₁
          where
          at : (i : Fin r) → Σ[ u ∈ fst Plane ] fst (fst e) (f u) ≡ h (v i)
          at i = read e (v i)

    abstract
      small : T.∥ GroupEquiv M J.group ∥₁ → Bound 4 (fst A.group)
      small = T.rec (isPropBound _ _) bound

  module Marked (small : Bound 4 (fst A.group)) (x y : fst A.group)
    (a : ¬ (fst x ≡ V.1g)) (b : ¬ (fst y ≡ V.1g)) (distinct : ¬ (fst x ≡ fst y)) where
    private
      module W = U.Adjoin x (U.line y)
      abstract
        outside : Outside (U.line y) x
        outside = ℤ/2-elim {A = λ i → ¬ (x ≡ fst (U.line y) i)}
          (λ t → a (cong fst t)) (λ t → distinct (cong fst t))

        mono : isInjective W.g
        mono = W.injects (U.line y) outside (λ i → T.∣ i , refl ∣₁)
          (U.base y (λ t → b (cong fst t)))

    chart : GroupEquiv Plane A.group
    chart = Full.chart 4 (positions 1) small W.g mono

    abstract
      first : fst (fst chart) (fone , fzero) ≡ x
      first = W.first

      second : fst (fst chart) (fzero , fone) ≡ y
      second = W.rest fone
