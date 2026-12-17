{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEndpoints where

private
  module ElevenMooreLive where
    -- The stable bracket ⟨α₁, 3ι, α₂⟩ has a fixed nonzero eightfold
    -- multiple. There is no need to identify the signs of the factors.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Sigma using (_×_; ≡-×)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StableStems.Vanishing using (fourth-stem)
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import EighthClassification using (C₂; Klein; eighth-stem)
    open import HigherStems.ScalarComposition using (degree)
    open import SuspensionComposition using (iterate; raise)
    open import ThreeByThree using (send)
    import HigherStems.Toda as Toda
    import TodaCoset
    import TodaRaise
    import ElevenMooreSeed as Seed
    import ElevenLower
    import ElevenBottom

    G = π'Gr 23 (S₊∙ 13)
    L = π'Gr 15 (S₊∙ 13)
    R = π'Gr 22 (S₊∙ 16)
    private
      open IsGroupHom
      V = π'Gr 23 (S₊∙ 16)
      e = eighth-stem 6
      read = Torsion.scale G (π'-comm 22 {A = S₊∙ 13}) 8
      E = iterate 13 2 10

      abstract
        two : (x : fst C₂) → pos 2 ℤ[ C₂ ]· x ≡ GroupStr.1g (snd C₂)
        two = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ GroupStr.1g (snd C₂)} refl refl

        pair : (x : fst Klein) → pos 2 ℤ[ Klein ]· x ≡ GroupStr.1g (snd Klein)
        pair (a , b) = ≡-× (two a) (two b)

        eight : (x : fst V) → pos 8 ℤ[ V ]· x ≡ 1π' 24
        eight x = multiply V x 4 2 ∙ cong (pos 4 ℤ[ V ]·_)
          (cong (pos 2 ℤ[ V ]·_) (sym (secEq (fst e) x))
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
          ∙ cong (fst (fst e)) (pair _) ∙ pres1 (snd e)) ∙ rUnitℤ· V (pos 4)

    module At (f : S₊∙ 16 →∙ S₊∙ 13) (g : S₊∙ 23 →∙ S₊∙ 16) where
      module B = Toda.Bracket f (degree 15 3) g
      private
        module C = TodaCoset.For f (degree 15 3) g
        abstract
          left : (x : fst C.L) → fst read (fst C.pre x) ≡ 1π' 24
          left x = cong (fst read) (cong (fst C.pre) (isContr→isProp (fourth-stem 7) x _)
            ∙ pres1 (snd C.pre)) ∙ pres1 (snd read)

          right : (x : fst C.R) → fst read (fst C.post x) ≡ 1π' 24
          right x = sym (homPresℤ· C.post x (pos 8)) ∙ cong (fst C.post) (eight x)
            ∙ pres1 (snd C.post)

      module Residue = C.Read read left right

      abstract
        exclude : (x : fst G) → B.Member x → ¬ (pos 8 ℤ[ G ]· x ≡ 1π' 24) →
          ¬ B.Member (1π' 24)
        exclude x h live z = live (Residue.independent (x , h) (1π' 24 , z) ∙ pres1 (snd read))

    module From (a : S₊∙ 6 →∙ S₊∙ 3) (b : S₊∙ 13 →∙ S₊∙ 6) where
      f = raise 5 2 10 a
      g = raise 12 5 10 b
      module Low = Toda.Bracket a (degree 5 3) b
      module High = At f g

      private
        module A = TodaRaise.Twice 3 a b
        module B = TodaRaise.Twice 3 (raise 5 2 2 a) (raise 12 5 2 b)
        module C = TodaRaise.Twice 3 (raise 5 2 4 a) (raise 12 5 4 b)
        module D = TodaRaise.Twice 3 (raise 5 2 6 a) (raise 12 5 6 b)
        module F = TodaRaise.Twice 3 (raise 5 2 8 a) (raise 12 5 8 b)

      abstract
        raise-member : (x : fst Seed.G) → Low.Member x → High.B.Member (fst E x)
        raise-member x u = F.send _ (D.send _ (C.send _ (B.send _ (A.send x u))))

        nonzero : (x : fst Seed.G) → pos 3 ℤ[ Seed.G ]· (pos 8 ℤ[ Seed.G ]· x) ≡ 1π' 14 →
          ¬ (pos 8 ℤ[ Seed.G ]· x ≡ 1π' 14) → ¬ (pos 8 ℤ[ G ]· fst E x ≡ 1π' 24)
        nonzero x p h z = h (ElevenBottom.double-reflect 1 _ p
          (ElevenLower.reflect _ (send (iterate 13 2 2) _ p) (homPresℤ· E x (pos 8) ∙ z)))

    Result = Σ[ f ∈ (S₊∙ 16 →∙ S₊∙ 13) ] Σ[ g ∈ (S₊∙ 23 →∙ S₊∙ 16) ]
      (pos 3 ℤ[ L ]· ∣ f ∣₂ ≡ 1π' 16) × (pos 3 ℤ[ R ]· ∣ g ∣₂ ≡ 1π' 23) ×
      (¬ Toda.Bracket.Member f (degree 15 3) g (1π' 24))

    abstract
      exists : T.∥ Result ∥₁
      exists = T.map (λ { (a , b , x , p , q , u , k , h) →
        let module M = From a b in M.f , M.g ,
          send (iterate 5 2 10) ∣ a ∣₂ p , send (iterate 12 5 10) ∣ b ∣₂ (Seed.right-period b q) ,
          M.High.exclude (fst E x) (M.raise-member x u) (M.nonzero x k h) }) Seed.exists

-- Changing the representatives at either end of ⟨α₁, 3, α₂⟩.
-- Every element of order three spans the whole subgroup killed by
-- three, separately in the third and seventh stable stems.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; Comm)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; image-postcompose)
open import HigherStems.HopfPrimary using (module Three; module Seven)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import DegreeEndpoints using (Zero)
open import MarkedSeventh using (seventh-stem)
import StemSeven.ThirdChart as Chart
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import ThirdEndpoints
import LongMooreBottom

module Span (G : Group₀) (comm : Comm G) (s : ℕ) (u : Inverse 3 s)
  (image : ImageBound 3 (pos s ℤ[ G ]·_)) where
  private
    module A = GroupStr (snd G)
    module K = Torsion G comm 3

  Killed : fst G → Type₀
  Killed x = pos 3 ℤ[ G ]· x ≡ A.1g

  Exact : fst G → Type₀
  Exact x = Killed x × (¬ (x ≡ A.1g))

  private
    abstract
      small : Bound 3 (fst K.group)
      small l f = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ K.scale
        (sym (snd u G (fst (f i)) (snd (f i)))
          ∙ cong (pos (fst u) ℤ[ G ]·_) (p i j r)
          ∙ snd u G (fst (f j)) (snd (f j))) })
        (image l (λ i → fst (f i)))

  abstract
    multiple : (x y : fst G) → Exact x → Killed y → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· x ≡ y
    multiple x y (p , nz) q = fst (invEq chart (y , q)) , cong fst (secEq chart (y , q))
      where
      module M = Chart.On.Inside G x p nz K.scale p
      chart : Fin 3 ≃ fst K.group
      chart = fst (M.chart small)

module Seventh (k : ℕ) where
  private
    e = Seven.stabilize k
    f = GroupEquiv→GroupHom e
    scale : fst (Seven.G k) → fst (Seven.G k)
    scale = pos 80 ℤ[ Seven.G k ]·_

    abstract
      image : ImageBound 3 scale
      image = image-via scale (λ z → fst f (pos 80 ℤ[ Seven.G 0 ]· z))
        (λ x → T.∣ invEq (fst e) x , homPresℤ· f _ (pos 80)
          ∙ cong scale (secEq (fst e) x) ∣₁)
        (image-postcompose (pos 80 ℤ[ Seven.G 0 ]·_) (fst f)
          (LongMooreBottom.Core.small (seventh-stem 0)))

  open Span (Seven.G k) (π'-comm (k + 14) {A = S₊∙ (Seven.dimension k)})
    80 (inverse 3 80 2 53 refl) image public

module Y = ThirdEndpoints.Axis 8
module Z = Seventh 7
F = Three.Representative 8
G = Seven.Representative 7

private
  d = degree 15 3

  -- A representative in the third stem desuspends. Hence the degree
  -- action on its target agrees with integer multiplication.
  abstract
    target : (f : F) (n : ℕ) → ∣ degree 12 n ∘∙ f ∣₂ ≡ pos n ℤ[ Y.G ]· ∣ f ∣₂
    target f n = prove ∣ f ∣₂
      where
      e : fst (Three.G 7) ≃ fst Y.G
      e = fst (Three.step 7)
      p : GroupHom Y.G Y.G
      p = π'∘∙Hom 15 (degree 12 n)
      prove : (x : fst Y.G) → fst p x ≡ pos n ℤ[ Y.G ]· x
      prove x = subst (λ u → fst p u ≡ pos n ℤ[ Y.G ]· u) (secEq e x)
        (ST.elim {B = λ v → fst p (fst e v) ≡ pos n ℤ[ Y.G ]· fst e v}
          (λ _ → ST.isSetPathImplicit) (λ v → target-degree v n) (invEq e x))

  module Change (f f' : F) (g g' : G)
    (u : Y.Exact ∣ f ∣₂) (v : Z.Exact ∣ g ∣₂)
    (u' : Y.Killed ∣ f' ∣₂) (v' : Z.Killed ∣ g' ∣₂) where
    a = Y.multiple ∣ f ∣₂ ∣ f' ∣₂ u u'
    b = Z.multiple ∣ g ∣₂ ∣ g' ∣₂ v v'
    h = degree 12 (fst a)
    k = degree 22 (fst b)

    abstract
      post : Zero f d g → Zero f' d g
      post z = Variation.SameLeftClass.member (h ∘∙ f) f' d g (target f (fst a) ∙ snd a) _
        (subst (Toda.Bracket.Member (h ∘∙ f) d g)
          (cong ∣_∣₂ (snd (post∘∙ _ h))) (Natural.Post.member h f d g _ z))

      pre : Zero f' d g → Zero f' d g'
      pre z = Natural.SameRightClass.member f' d (g ∘∙ k) g' (source-degree 22 (fst b) g ∙ snd b) _
        (subst (Toda.Bracket.Member f' d (g ∘∙ k))
          (cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))) (Natural.Pre.member f' d g k _ z))

abstract
  live : (f : F) (g : G) → Y.Exact ∣ f ∣₂ → Z.Exact ∣ g ∣₂ → ¬ Zero f d g
  live f g u v z = T.rec isProp⊥ (λ { (f' , g' , u' , v' , nz) →
    let module C = Change f f' g g' u v u' v' in nz (C.pre (C.post z)) }) ElevenMooreLive.exists
