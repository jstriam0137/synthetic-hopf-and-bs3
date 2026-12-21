{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenJamesKernel where

-- The James boundary out of π₁₆(S⁵) has sixteen distinct binary
-- values. Every nonzero binary involution in its kernel therefore
-- spans the entire binary kernel.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; compIso; idIso; invIso)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isInKer; isMono; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ElevenIntegral using (G; AtTwo; Binary; module K)
open import SevenFibreHopf using (module Adj)
open import EleventhDescent using (A)
open import ThirdJamesMark using (module L)
open import HopfLiftDesuspension using (lift-over-sphere)
open import FibreCohomology using (down)
open import TwelfthJamesBoundary using (module Target)
import JamesTest
import JamesConnectivity
import NineJamesDetection as Detection
import HopfFaithful
import ThirdExponent
import ElevenUnstable
import ElevenLowExponent
import TwelfthBottom
import TwelfthJamesColumn
import TwelfthThreeAxes
import TwelfthJamesImage
import BinaryExponent
import BoundaryLine
open IsGroupHom

private
  module A₂ = Adj (S₊∙ 2) 13
  module A₄ = Adj (S₊∙ 4) 14
  post = π'∘∙Hom 13 HopfMap
  code : Iso (Fin 16) (fst Binary)
  code = invIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2})) (Iso-Fin×Fin-Fin· {4} {4}))

  abstract
    onto : isSurjective post
    onto = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let (u , e) = lift-over-sphere 11 f in T.∣ S.∣ u ∣₂ , cong S.∣_∣₂ e ∣₁

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = TwelfthJamesColumn.On h p
  module F = J.F
  module D = J.G
  W = π'Gr 13 F.fib
  include = compGroupHom post (D.A→B 13)
  d = compGroupHom A₄.down (F.B→fib 13)
  H = L.H h 14

  abstract
    exact : (x : π' 16 (S₊∙ 3)) → isInKer d (fst H x)
    exact x = F.Im-A→B⊂Ker-B→fib 13 _
      T.∣ fst (L.Source.down 14) x , sym (Iso.ret (fst A₄.adj) _) ∣₁

  private
    -- The preceding James invariant is injective by the two
    -- computed axes in the twelfth stem.
    module Axes = TwelfthThreeAxes.At h p
    j = F.fib→A 13
    module B = GroupStr (snd A)
    module V = Detection.For D.fib (JamesConnectivity.On.connected-four h p)
    R = π'Gr 13 D.fib
    half = V.halves 11 (λ Z two → down Z 14 (J.acyclic Z two))
    project = D.fib→A 13
    mono = isInjective→isMono post (HopfFaithful.At.injective 12)

  abstract
    trivial : (v : fst W) → isInKer j v
    trivial v = isoFunInjective (fst A₂.adj) _ _
      (T.rec (S.squash₂ _ _) (λ { (x , e) →
        sym e ∙ cong (fst TwelfthThreeAxes.axes)
          (TwelfthJamesImage.mono {x} {1π' 12}
            (sym (Axes.reads x) ∙ cong (fst Axes.J.H) e ∙ kills
              ∙ sym (pres1 (snd TwelfthJamesImage.image))))
          ∙ pres1 (snd TwelfthThreeAxes.axes) ∙ sym (pres1 (snd A₂.up)) })
        (TwelfthBottom.all (fst A₂.up (fst j v))))
      where
      kills : isInKer Axes.J.H (fst A₂.up (fst j v))
      kills = cong (fst (compGroupHom (F.A→B 13) (L.Target.up 13)))
        (Iso.ret (fst A₂.adj) (fst j v))
        ∙ cong (fst (L.Target.up 13)) (F.Im-fib→A⊂Ker-A→B 13 _ T.∣ v , refl ∣₁)
        ∙ pres1 (snd (L.Target.up 13))

    incoming : (v : fst W) → isInIm d v
    incoming v = T.map (λ { (u , t) → fst A₄.up u , cong (fst (F.B→fib 13))
      (Iso.ret (fst A₄.adj) u) ∙ t }) (F.Ker-fib→A⊂Im-B→fib 13 v (trivial v))

  private
    abstract
      deep : (x : fst G) → isInKer include x →
        T.∥ Σ[ u ∈ fst G ] pos 8 ℤ[ G ]· u ≡ x ∥₁
      deep x z = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (v₁ , t₁) →
        T.rec T.squash₁ (λ { (v₂ , t₂) → T.rec T.squash₁ (λ { (w , q) →
          T.map (λ { (u , r) → u , mono {pos 8 ℤ[ G ]· u} {x}
            (homPresℤ· post u (pos 8) ∙ cong (pos 8 ℤ[ π'Gr 13 (S₊∙ 2) ]·_) r
              ∙ sym (homPresℤ· project w (pos 8)) ∙ cong (fst project)
                (multiply R w 4 2 ∙ cong (pos 4 ℤ[ R ]·_) q
                  ∙ multiply R v₂ 2 2 ∙ cong (pos 2 ℤ[ R ]·_) t₂ ∙ t₁) ∙ t) })
            (onto (fst project w)) }) (half v₂) }) (half v₁) }) (half v) })
        (D.Ker-A→B⊂Im-fib→A 13 (fst post x) z)

      reflect : (x : fst G) → Period 8 G x → isInKer include x → x ≡ 1π' 14
      reflect x s r = T.rec (S.squash₂ _ _) (λ { (v , t) →
        sym t ∙ ThirdExponent.eight 6 v (multiply G v 8 8 ∙ cong (pos 8 ℤ[ G ]·_) t ∙ s) }) (deep x r)

    include₂ : GroupHom (K.L.group 8) W
    fst include₂ x = fst include (fst x)
    snd include₂ = makeIsGroupHom (λ x y → pres· (snd include) _ _)
    d₂ : GroupHom Target.B W
    fst d₂ x = fst d (fst x)
    snd d₂ = makeIsGroupHom (λ x y → pres· (snd d) _ _)

    abstract
      inject : isMono include₂
      inject = isInjective→isMono include₂ λ x r → kerGroup≡ (K.L.scale 8) (reflect (fst x) (snd x) r)

      hit : (y : fst (K.L.group 8)) → isInIm d₂ (fst include₂ y)
      hit y = T.map (λ { (z , t) →
        (pos 7 ℤ[ A ]· (pos 63 ℤ[ A ]· z) ,
          BinaryExponent.times A 7 8 _ (sym (multiply A z 8 63) ∙ ElevenLowExponent.five z)) ,
        homPresℤ· d _ (pos 7)
          ∙ cong (pos 7 ℤ[ W ]·_) (homPresℤ· d z (pos 63) ∙ cong (pos 63 ℤ[ W ]·_) t)
          ∙ snd (inverse 8 63 7 55 refl) W _ (send {n = 8} include (fst y) (snd y)) })
          (incoming (fst include₂ y))

    module With (e : AtTwo) where
      table : Iso (Fin 16) (fst (K.L.group 8))
      table = compIso code (equivToIso (fst e))
      line : Fin 16 → fst W
      line i = fst include₂ (Iso.fun table i)
      distinct : {i j : Fin 16} → line i ≡ line j → i ≡ j
      distinct {i} {j} r = isoFunInjective table i j (inject {Iso.fun table i} {Iso.fun table j} r)

      module Count (q : fst A) (killed : isInKer d q) (twice : Period 2 A q) (live : ¬ (q ≡ B.1g)) where
        point : fst Target.B
        point = q , multiply A q 4 2 ∙ cong (pos 4 ℤ[ A ]·_) twice ∙ rUnitℤ· A (pos 4)
        module C = BoundaryLine.At {n = 16} d₂ Target.small line distinct
          (λ i → hit (Iso.fun table i)) point killed
          (kerGroup≡ Target.AtTwo.scale (cong (q B.·_) (sym (B.·IdR q)) ∙ twice))
          (λ t → live (cong fst t))

  abstract
    reflect-two : (x : π' 14 (S₊∙ 2)) → Period 2 (π'Gr 13 (S₊∙ 2)) x →
      isInKer (D.A→B 13) x → x ≡ 1π' 14
    reflect-two x t r = T.rec (S.squash₂ _ _) (λ { (v , e) →
      let u = HopfFaithful.At.injective 12 (pos 2 ℤ[ G ]· v)
                (homPresℤ· post v (pos 2) ∙ cong (pos 2 ℤ[ π'Gr 13 (S₊∙ 2) ]·_) e ∙ t)
      in sym e ∙ cong (fst post) (reflect v
        (multiply G v 4 2 ∙ cong (pos 4 ℤ[ G ]·_) u ∙ rUnitℤ· G (pos 4))
        (cong (fst (D.A→B 13)) e ∙ r)) ∙ pres1 (snd post) }) (onto x)

    cover : (q : fst A) → isInKer d q → Period 2 A q → ¬ (q ≡ B.1g) →
      (x : fst A) → Period 8 A x → isInKer d x → T.∥ (x ≡ B.1g) ⊎ (x ≡ q) ∥₁
    cover q killed twice live x t r = T.rec T.squash₁ (λ e →
      T.map (Cubical.Data.Sum.Base.map (cong fst) (cong fst))
        (With.Count.C.cases e q killed twice live (x , t) r)) ElevenUnstable.binary
