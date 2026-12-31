{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InvolutiveBasis where

-- Extend a marked subgroup by a new involution, searching only
-- among the old elements of order dividing two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; ≃-×)
open import Cubical.Relation.Nullary using (¬_; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (Period)
open import ChosenCharts using (C; _⊕_)
open import FiniteKernelLift using (Family)
open import SevenSplit using (module Extend)
open import InvolutionKeys using (Keys; two; eight; product)
open import BinaryInvolutions using (Large; module Line; module Along)
open import BinarySaturation using (Part; Size)
open import KernelLabels using (widen)
import FiniteBinaryAxes as Axes
open IsGroupHom

module ExtendByOne {G : Group₀} (c : Comm G) (d : Discrete (fst G))
  (n : ℕ) (bits : Family n (fst G)) (small : (i : Fin n) → Period 2 G (fst bits i))
  {K : Group₀} {m : ℕ} (a : Keys K m) (more : m < n)
  (i : GroupHom K G) (mono : isInjective i) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd K)
    module Search = Axes.Find d m n more (λ j → fst i (Keys.at a j)) (fst bits) (snd bits)
      using (outside)
  new : fst G
  new = fst bits (fst Search.outside)
  module E = Extend K G i c new (small (fst Search.outside)) using (first; hom; last)
  open E public using (hom; first; last)

  private
    outside : (k : fst K) → ¬ (fst i k A.· new ≡ A.1g)
    outside k p = snd Search.outside (fst key , cong (fst i) (snd key) ∙ q)
      where
      q : fst i (B.inv k) ≡ new
      q = presinv (snd i) k ∙ GroupTheory.·CancelL G (fst i k) (A.·InvR _ ∙ sym p)
      key = Keys.cover a (B.inv k) (mono _ (homPresℤ· i _ (pos 2)
        ∙ cong (pos 2 ℤ[ G ]·_) q ∙ small (fst Search.outside)))

  abstract
    injective : isInjective hom
    injective (k , b) = ℤ/2-elim
      {A = λ u → isInKer hom (k , u) → (k , u) ≡ (B.1g , fzero)}
      (λ p → ≡-× (mono k (sym (first k) ∙ p)) refl)
      (λ p → Empty.rec (outside k p)) b

Model = C 8 ⊕ (C 2 ⊕ C 2)
indices : Fin 32 ≃ fst Model
indices = compEquiv (invEquiv (factorEquiv {8} {4}))
  (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))

module At {G : Group₀} (c : Comm G) where
  module A = Along {G} c
  module B = Torsion G c 8
  module W = Torsion G c 2
  private
    u : Comm B.group
    u x y = kerGroup≡ B.scale (c (fst x) (fst y))

  module Given (e : Fin 32 ≃ Part G) (bits : Family 8 (fst W.group))
    (x : fst B.group) (live : ¬ Period 4 G (fst x)) where
    private module S = A.AtSize 32 e
    private
      order : Period 8 B.group x
      order = kerGroup≡ B.scale (snd x)
      large : ¬ Period 4 B.group x
      large t = live (cong fst t)
      vals : Family 8 (fst B.group)
      vals = (λ i → fst (fst bits i) , widen G 1 3 (2 , refl) _ (snd (fst bits i))) ,
        λ p → snd bits (kerGroup≡ W.scale (cong fst p))
      killed : (i : Fin 8) → Period 2 B.group (fst vals i)
      killed i = kerGroup≡ B.scale (snd (fst bits i))

    module L = Line {B.group} x order large
    module Add = ExtendByOne {B.group} u (S.dec 3) 8 vals killed
    module P = Add eight (5 , refl) L.hom L.injective using (first; hom; injective)
    module Q = Add (product eight two) (3 , refl) P.hom P.injective using (first; hom; injective)
    map : GroupHom Model B.group
    map = (λ { (a , b , z) → fst Q.hom ((a , b) , z) }) ,
      makeIsGroupHom (λ { (a , b , z) (l , m , n) → pres· (snd Q.hom) ((a , b) , z) ((l , m) , n) })
    injective : isInjective map
    injective (a , b , z) p = cong (λ { ((i , j) , k) → i , j , k })
      (Q.injective ((a , b) , z) p)

    module Full = Axes.Full 32 indices (S.upper 3) map injective using (chart)
    open Full public using (chart)

    abstract
      first : fst (fst chart) (fone , fzero , fzero) ≡ x
      first = Q.first _ ∙ P.first _ ∙ GroupStr.·IdR (snd B.group) x

  abstract
    chart : Size 32 G → A.Involutions 8 → A.Exponent → Large G →
      T.∥ GroupEquiv Model B.group ∥₁
    chart s b exp l = T.rec2 T.squash₁ (λ e v → T.map
      (λ { (x , p) → Given.chart e v (fst x , exp x) p }) l) s b
