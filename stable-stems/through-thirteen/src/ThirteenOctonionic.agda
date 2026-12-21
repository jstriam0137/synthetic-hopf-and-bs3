{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenOctonionic where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
import Cubical.Data.Empty as Empty
open import StemThree.CyclicPower using (module Generated)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import ThirteenSeven using (A₇; E₇; stabilize; two)
open import ThirteenJames using (A₈; Stable)
open import ThirteenRelation using (post)
open import ThirteenBinary using (δν²; module Q; bottom; kernel)
open import ThirteenComplete using (C₃; module Base)
import ThirteenOddSpheres as Odd
import DeltaNuSquare
import DeltaWhitehead
import OctonionicSplitting as Oct
import ProductLift
open IsGroupHom

C₂ = ℤGroup/ 2
private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd A₈)
  module Binary = Generated A₇ δν² 1 (two δν² bottom)
  module Ternary = Generated A₇ Odd.Seven.generator 2 Odd.Seven.three

  abstract
    projects : (i : fst C₃) → fst stabilize (Ternary.map i) ≡ fst (fst Base.chart) i
    projects i = homPresℤ· stabilize Odd.Seven.generator (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ Stable ]·_) Odd.Seven.projects

    odd-mono : isInjective (compGroupHom Ternary.hom stabilize)
    odd-mono i t = sym (retEq (fst Base.chart) i)
      ∙ cong (invEq (fst Base.chart)) (sym (projects i) ∙ t ∙ sym (pres1 (snd Base.chart)))
      ∙ retEq (fst Base.chart) (0 , tt)

    odd-onto : (x : fst A₇) → isInIm (compGroupHom Ternary.hom stabilize) (fst stabilize x)
    odd-onto x = let i = invEq (fst Base.chart) (fst stabilize x) in
      T.∣ i , projects i ∙ secEq (fst Base.chart) _ ∣₁

    binary-mono : isInjective Binary.hom
    binary-mono = ℤ/2-elim {A = λ i → isInKer Binary.hom i → i ≡ (0 , tt)}
      (λ _ → refl) (λ t → Empty.rec (DeltaNuSquare.nonzero (sym (A.·IdR δν²) ∙ t)))

    killed : (i : fst C₂) → isInKer stabilize (Binary.map i)
    killed i = homPresℤ· stabilize δν² (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ Stable ]·_) bottom ∙ rUnitℤ· Stable (pos (fst i))

    covers : (x : fst A₇) → isInKer stabilize x → isInIm Binary.hom x
    covers x t = T.map (Sum.rec (λ u → (0 , tt) , sym u)
      (λ u → (1 , tt) , A.·IdR δν² ∙ sym u)) (kernel x t)

  module Chart = ProductLift.Split (π'-comm 18 {A = S₊∙ 7}) stabilize
    Ternary.hom Binary.hom odd-mono binary-mono killed covers odd-onto

twenty-seven : GroupEquiv (DirProd C₃ C₂) A₇
twenty-seven = Chart.chart

twenty-one-eight : GroupEquiv (DirProd C₂ (DirProd C₃ C₂)) A₈
twenty-one-eight = compGroupEquiv (GroupEquivDirProd (sixth-stem 7) twenty-seven) (Oct.splitting 19)

module OnSeven where
  private read = fst (fst twenty-seven)
  abstract
    odd : read ((1 , tt) , (0 , tt)) ≡ Odd.Seven.generator
    odd = A.·IdR _ ∙ A.·IdR _

    binary : read ((0 , tt) , (1 , tt)) ≡ δν²
    binary = A.·IdL _ ∙ A.·IdR _

module OnEight where
  private
    read = fst (fst twenty-one-eight)
    abstract
      tail : (z : fst (DirProd C₃ C₂)) → read ((0 , tt) , z) ≡ fst E₇ (fst (fst twenty-seven) z)
      tail z = Oct.formula 19 (fst (fst (sixth-stem 7)) (0 , tt)) (fst (fst twenty-seven) z)
        ∙ cong (B._· fst E₇ (fst (fst twenty-seven) z))
        (cong (fst post) (pres1 (snd (sixth-stem 7))) ∙ pres1 (snd post)) ∙ B.·IdL _

  abstract
    suspend : (z : fst (DirProd C₃ C₂)) → read ((0 , tt) , z) ≡ fst E₇ (fst (fst twenty-seven) z)
    suspend = tail

    hopf : read ((1 , tt) , (0 , tt) , (0 , tt)) ≡ fst post Q.top
    hopf = Oct.formula 19 (fst (fst (sixth-stem 7)) (1 , tt)) (fst (fst twenty-seven) ((0 , tt) , (0 , tt)))
      ∙ cong₂ B._·_ (cong (fst post) (sixth-stem-at-one 7))
      (cong (fst E₇) (pres1 (snd twenty-seven)) ∙ pres1 (snd E₇)) ∙ B.·IdR _

    odd : read ((0 , tt) , (1 , tt) , (0 , tt)) ≡ fst E₇ Odd.Seven.generator
    odd = tail ((1 , tt) , (0 , tt)) ∙ cong (fst E₇) OnSeven.odd

    whitehead : read ((0 , tt) , (0 , tt) , (1 , tt)) ≡ Q.square
    whitehead = tail ((0 , tt) , (1 , tt)) ∙ cong (fst E₇) OnSeven.binary ∙ DeltaWhitehead.suspension

-- Through the octonionic splitting the next suspension remembers the
-- Hopf coordinate and stabilization, and forgets the Whitehead class.
open import Cubical.Data.Sigma using (≡-×)
open import ThirteenComplete using (twenty-two-nine)
open import ThirteenJames using (E₈)
import ThirteenSplitting as N
import ThirteenRelation as R
import ThirteenSeven as Seven

module Suspension where
  private
    module X = GroupStr (snd Stable)
    v₇ = fst (fst twenty-seven)
    v₈ = fst (fst twenty-one-eight)
    v₉ = fst (fst twenty-two-nine)
    e = fst (Oct.splitting 19)
    s = fst (sixth-stem 7)

    abstract
      stable : (j : fst C₃) (d : fst C₂) → fst stabilize (v₇ (j , d)) ≡ fst (fst Base.chart) j
      stable j d = pres· (snd stabilize) (Ternary.map j) (Binary.map d)
        ∙ cong₂ X._·_ (projects j) (killed d) ∙ X.·IdR _

  abstract
    seven : (z : fst (DirProd C₃ C₂)) → fst E₇ (v₇ z) ≡ v₈ ((0 , tt) , z)
    seven z = sym (OnEight.suspend z)

    eight : (b : fst C₂) (j : fst C₃) (d : fst C₂) →
      fst E₈ (v₈ (b , j , d)) ≡ v₉ (b , j)
    eight b j d = sym (retEq (fst N.coordinates) (fst E₈ x))
      ∙ cong (invEq (fst N.coordinates)) (≡-×
        (cong (invEq s) (R.along x ∙ cong fst split) ∙ retEq s b)
        (sym (Seven.project x) ∙ cong (fst stabilize) (cong snd split) ∙ stable j d))
      where
      x : fst A₈
      x = v₈ (b , j , d)
      split : invEq e x ≡ (fst s b , v₇ (j , d))
      split = retEq e (fst s b , v₇ (j , d))
